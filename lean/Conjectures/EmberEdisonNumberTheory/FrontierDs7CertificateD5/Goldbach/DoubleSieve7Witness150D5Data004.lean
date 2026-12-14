import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data004 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0089Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3712, 3808, 4000, 8304, 8976], 8⟩, ⟨⟨3615358, 0⟩, ⟨0, 0⟩, ⟨17769204, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![3684, 3738, 3846, 8220, 9312], 8⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![2286, 2295, 2313, 5088, 6018], 5⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨22000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk01_first : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk01_second : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk01_third : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk01_fourth : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk01_fifth : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0089Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5643, 5841, 5976, 6012, 8928], 9⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨0, 0⟩, ⟨9238456, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk02_first : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk02_second : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk02_third : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk02_fourth : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089Chunk02_fifth : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0089 : List (SampleRow 5) :=
  w150D5Samples0089Chunk01 ++ w150D5Samples0089Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089_first {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_first, w150D5Samples0089Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089_second {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_second, w150D5Samples0089Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089_third {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_third, w150D5Samples0089Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_fourth, w150D5Samples0089Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0089_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_fifth, w150D5Samples0089Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0090Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6867, 7569, 7968, 8016, 12780], 12⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨0, 0⟩, ⟨9238456, 0⟩⟩⟩,
  ⟨⟨![6354, 7398, 7968, 8016, 13464], 12⟩, ⟨⟨0, 3153872⟩, ⟨0, 0⟩, ⟨6384582, 0⟩, ⟨0, 0⟩, ⟨9238456, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090Chunk01_first : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090Chunk01_second : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090Chunk01_third : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090Chunk01_fourth : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090Chunk01_fifth : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0090 : List (SampleRow 5) :=
  w150D5Samples0090Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090_first {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090_second {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090_third {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0090_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0091Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6084, 7020, 7968, 8016, 14112], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨14666668, 0⟩, ⟨20460680, 0⟩⟩⟩,
  ⟨⟨![4632, 6300, 6624, 6672, 11772], 10⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2769198, 0⟩, ⟨14666668, 0⟩, ⟨31802558, 0⟩⟩⟩,
  ⟨⟨![4200, 4920, 5304, 5328, 9048], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨8307662, 0⟩, ⟨0, 0⟩, ⟨9238456, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091Chunk01_first : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091Chunk01_second : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091Chunk01_third : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091Chunk01_fourth : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091Chunk01_fifth : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0091 : List (SampleRow 5) :=
  w150D5Samples0091Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091_first {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091_second {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091_third {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0091_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0092Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4164, 4908, 5304, 5352, 9072], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6461508, 0⟩, ⟨0, 0⟩, ⟨15437388, 0⟩⟩⟩,
  ⟨⟨![6192, 7296, 7968, 8016, 13728], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4615354, 0⟩, ⟨0, 0⟩, ⟨21636320, 0⟩⟩⟩,
  ⟨⟨![3264, 4584, 4632, 4668, 8052], 7⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2153814, 0⟩, ⟨0, 0⟩, ⟨32978198, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092Chunk01_first : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092Chunk01_second : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092Chunk01_third : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092Chunk01_fourth : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092Chunk01_fifth : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0092 : List (SampleRow 5) :=
  w150D5Samples0092Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092_first {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092_second {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092_third {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0092_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0093Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4410, 4806, 5976, 6012, 11196], 9⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨6666668, 0⟩, ⟨20460680, 0⟩⟩⟩,
  ⟨⟨![4632, 5388, 6624, 6672, 12684], 10⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2769198, 0⟩, ⟨6666668, 0⟩, ⟨31802558, 0⟩⟩⟩,
  ⟨⟨![5064, 5124, 7287, 7341, 14784], 11⟩, ⟨⟨6769206, 0⟩, ⟨0, 0⟩, ⟨307658, 0⟩, ⟨6666668, 0⟩, ⟨43144436, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093Chunk01_first : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093Chunk01_second : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093Chunk01_third : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093Chunk01_fourth : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093Chunk01_fifth : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0093 : List (SampleRow 5) :=
  w150D5Samples0093Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093_first {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093_second {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093_third {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0093_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0094Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3660, 3684, 5295, 5337, 10824], 8⟩, ⟨⟨0, 21846180⟩, ⟨0, 48000000⟩, ⟨0, 28307720⟩, ⟨14666668, 0⟩, ⟨43144436, 0⟩⟩⟩,
  ⟨⟨![7476, 7772, 7992, 8088, 11872], 12⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨14, 0⟩, ⟨7273058, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094Chunk01_first : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094Chunk01_second : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094Chunk01_third : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094Chunk01_fourth : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094Chunk01_fifth : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0094 : List (SampleRow 5) :=
  w150D5Samples0094Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094_first {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094_second {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094_third {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0094_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0095Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9060, 10060, 10656, 10784, 17040], 16⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨14, 0⟩, ⟨7273058, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095Chunk01_first : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095Chunk01_second : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095Chunk01_third : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095Chunk01_fourth : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095Chunk01_fifth : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0095 : List (SampleRow 5) :=
  w150D5Samples0095Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095_first {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095_second {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095_third {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0095_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0096Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8388, 9836, 10656, 10784, 17936], 16⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨7961506, 0⟩, ⟨14, 0⟩, ⟨7273060, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096Chunk01_first : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096Chunk01_second : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096Chunk01_third : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096Chunk01_fourth : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096Chunk01_fifth : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0096 : List (SampleRow 5) :=
  w150D5Samples0096Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096_first {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096_second {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096_third {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0096_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0097Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6234, 7358, 7992, 8096, 13520], 12⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨6115354, 0⟩, ⟨14, 0⟩, ⟨13471990, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097Chunk01_first : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097Chunk01_second : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097Chunk01_third : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097Chunk01_fourth : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097Chunk01_fifth : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0097 : List (SampleRow 5) :=
  w150D5Samples0097Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097_first {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097_second {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097_third {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0097_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0098Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8952, 10628, 11992, 12136, 21092], 18⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨14666682, 0⟩, ⟨19587160, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098Chunk01_first : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098Chunk01_second : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098Chunk01_third : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098Chunk01_fourth : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098Chunk01_fifth : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0098 : List (SampleRow 5) :=
  w150D5Samples0098Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098_first {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098_second {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098_third {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0098_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0099Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5512, 7560, 7960, 8088, 14080], 12⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2769198, 0⟩, ⟨150666682, 0⟩, ⟨185758312, 0⟩⟩⟩,
  ⟨⟨![6210, 7350, 7968, 8088, 13584], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6461508, 0⟩, ⟨14, 0⟩, ⟨13471990, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099Chunk01_first : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099Chunk01_second : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099Chunk01_third : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099Chunk01_fourth : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099Chunk01_fifth : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0099 : List (SampleRow 5) :=
  w150D5Samples0099Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099_first {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099_second {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099_third {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0099_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0100Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8648, 10404, 11324, 11460, 19364], 17⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4615354, 0⟩, ⟨14, 0⟩, ⟨20857032, 0⟩⟩⟩,
  ⟨⟨![3688, 5260, 5300, 5392, 9160], 8⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2153814, 0⟩, ⟨136000014, 0⟩, ⟨187028184, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100Chunk01_first : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100Chunk01_second : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100Chunk01_third : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100Chunk01_fourth : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100Chunk01_fifth : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0100 : List (SampleRow 5) :=
  w150D5Samples0100Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100_first {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100_second {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100_third {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0100_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0101Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6720, 7416, 9328, 9440, 17496], 14⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨6666682, 0⟩, ⟨19587160, 0⟩⟩⟩,
  ⟨⟨![5512, 6396, 7960, 8088, 15244], 12⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2769198, 0⟩, ⟨142666682, 0⟩, ⟨185758312, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101Chunk01_first : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101Chunk01_second : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101Chunk01_third : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101Chunk01_fourth : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101Chunk01_fifth : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0101 : List (SampleRow 5) :=
  w150D5Samples0101Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101_first {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101_second {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101_third {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0101_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0102Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5496, 5524, 7948, 8088, 16144], 12⟩, ⟨⟨6769206, 0⟩, ⟨0, 0⟩, ⟨307658, 0⟩, ⟨278666682, 0⟩, ⟨351929464, 0⟩⟩⟩,
  ⟨⟨![3652, 3660, 5288, 5392, 10808], 8⟩, ⟨⟨0, 21846180⟩, ⟨0, 48000000⟩, ⟨0, 28307720⟩, ⟨286666682, 0⟩, ⟨351929464, 0⟩⟩⟩,
  ⟨⟨![5064, 5208, 5328, 6144, 7056], 8⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨32000020, 0⟩, ⟨38076916, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102Chunk01_first : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102Chunk01_second : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102Chunk01_third : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102Chunk01_fourth : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102Chunk01_fifth : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0102 : List (SampleRow 5) :=
  w150D5Samples0102Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102_first {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102_second {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102_third {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0102_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0103Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5607, 5829, 5976, 6852, 8136], 9⟩, ⟨⟨9230742, 0⟩, ⟨0, 0⟩, ⟨0, 21384642⟩, ⟨8000020, 0⟩, ⟨41764096, 0⟩⟩⟩,
  ⟨⟨![5571, 5817, 6012, 6828, 8172], 9⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨5333354, 0⟩, ⟨26038454, 0⟩⟩⟩,
  ⟨⟨![4860, 5028, 5328, 6120, 7464], 8⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨5333354, 0⟩, ⟨26038454, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103Chunk01_first : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103Chunk01_second : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103Chunk01_third : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103Chunk01_fourth : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103Chunk01_fifth : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0103 : List (SampleRow 5) :=
  w150D5Samples0103Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103_first {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103_second {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103_third {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0103_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0104Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6804, 7584, 7992, 9096, 11724], 12⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666688, 0⟩, ⟨15501916, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104Chunk01_first : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104Chunk01_second : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104Chunk01_third : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104Chunk01_fourth : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104Chunk01_fifth : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0104 : List (SampleRow 5) :=
  w150D5Samples0104Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104_first {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104_second {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104_third {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0104_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0105Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9570, 9962, 10656, 11580, 15832], 16⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨22, 0⟩, ⟨4965378, 0⟩⟩⟩,
  ⟨⟨![3816, 4944, 5328, 6120, 8592], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 2153870⟩, ⟨10000022, 0⟩, ⟨21999780, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105Chunk01_first : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105Chunk01_second : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105Chunk01_third : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105Chunk01_fourth : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105Chunk01_fifth : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0105 : List (SampleRow 5) :=
  w150D5Samples0105Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105_first {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105_second {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105_third {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0105_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0106Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6168, 6888, 7992, 9096, 13056], 12⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨7384592, 0⟩, ⟨7333356, 0⟩, ⟨11463242, 0⟩⟩⟩,
  ⟨⟨![4128, 5112, 5328, 5952, 8280], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666688, 0⟩, ⟨15501916, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106Chunk01_first : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106Chunk01_second : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106Chunk01_third : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106Chunk01_fourth : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106Chunk01_fifth : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0106 : List (SampleRow 5) :=
  w150D5Samples0106Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106_first {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106_second {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106_third {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0106_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0107Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5916, 7584, 7992, 9096, 12612], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 153870⟩, ⟨2666688, 0⟩, ⟨21700848, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107Chunk01_first : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107Chunk01_second : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107Chunk01_third : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107Chunk01_fourth : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107Chunk01_fifth : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0107 : List (SampleRow 5) :=
  w150D5Samples0107Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107_first {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107_second {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107_third {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0107_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0108Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10914, 12406, 13320, 14096, 21264], 20⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨22, 0⟩, ⟨4965378, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108Chunk01_first : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108Chunk01_second : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108Chunk01_third : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108Chunk01_fourth : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108Chunk01_fifth : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0108 : List (SampleRow 5) :=
  w150D5Samples0108Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108_first {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108_second {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108_third {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0108_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0109Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9504, 10764, 11988, 13236, 19308], 18⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨9384592, 0⟩, ⟨22, 0⟩, ⟨11164310, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109Chunk01_first : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109Chunk01_second : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109Chunk01_third : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109Chunk01_fourth : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109Chunk01_fifth : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0109 : List (SampleRow 5) :=
  w150D5Samples0109Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109_first {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109_second {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109_third {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0109_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0110Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7932, 9204, 10656, 11856, 17952], 16⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨6423052, 0⟩, ⟨7333356, 0⟩, ⟨11463242, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110Chunk01_first : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110Chunk01_second : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110Chunk01_third : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110Chunk01_fourth : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110Chunk01_fifth : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0110 : List (SampleRow 5) :=
  w150D5Samples0110Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110_first {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110_second {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110_third {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0110_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0111Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6270, 7370, 7992, 8144, 13424], 12⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨10269204, 0⟩, ⟨22, 0⟩, ⟨4965378, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111Chunk01_first : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111Chunk01_second : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111Chunk01_third : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111Chunk01_fourth : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111Chunk01_fifth : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0111 : List (SampleRow 5) :=
  w150D5Samples0111Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111_first {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111_second {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111_third {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0111_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0112Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10290, 12230, 13320, 13712, 22448], 20⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨8423052, 0⟩, ⟨22, 0⟩, ⟨11164310, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112Chunk01_first : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112Chunk01_second : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112Chunk01_third : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112Chunk01_fourth : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112Chunk01_fifth : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0112 : List (SampleRow 5) :=
  w150D5Samples0112Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112_first {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112_second {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112_third {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0112_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0113Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5937, 6867, 7968, 8844, 13584], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6769206, 0⟩, ⟨7333356, 0⟩, ⟨11463242, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113Chunk01_first : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113Chunk01_second : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113Chunk01_third : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113Chunk01_fourth : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113Chunk01_fifth : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0113 : List (SampleRow 5) :=
  w150D5Samples0113Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113_first {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113_second {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113_third {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0113_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0114Chunk01 : List (SampleRow 5) := [
  ⟨⟨![11196, 13040, 15316, 16468, 26780], 23⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4076898, 0⟩, ⟨13777800, 0⟩, ⟨21143584, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114Chunk01_first : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114Chunk01_second : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114Chunk01_third : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114Chunk01_fourth : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114Chunk01_fifth : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0114 : List (SampleRow 5) :=
  w150D5Samples0114Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114_first {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114_second {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114_third {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0114_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0115Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3664, 5040, 5296, 5424, 9376], 8⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨0, 137153872⟩, ⟨152444466, 0⟩, ⟨186276274, 0⟩⟩⟩,
  ⟨⟨![6138, 7326, 7968, 8184, 13584], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨8769206, 0⟩, ⟨22, 0⟩, ⟨11164310, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115Chunk01_first : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115Chunk01_second : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115Chunk01_third : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115Chunk01_fourth : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115Chunk01_fifth : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0115 : List (SampleRow 5) :=
  w150D5Samples0115Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115_first {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115_second {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115_third {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0115_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0116Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6572, 7968, 8660, 8820, 14780], 13⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6076898, 0⟩, ⟨6444466, 0⟩, ⟨20844652, 0⟩⟩⟩,
  ⟨⟨![2296, 3292, 3308, 3388, 5716], 5⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨0, 135153872⟩, ⟨145111132, 0⟩, ⟨185977342, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116Chunk01_first : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116Chunk01_second : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116Chunk01_third : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116Chunk01_fourth : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116Chunk01_fifth : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0116 : List (SampleRow 5) :=
  w150D5Samples0116Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116_first {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116_second {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116_third {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0116_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0117Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7494, 8130, 10648, 11492, 19836], 16⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4076898, 0⟩, ⟨5777800, 0⟩, ⟨21143584, 0⟩⟩⟩,
  ⟨⟨![3664, 4248, 5296, 5424, 10168], 8⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨0, 137153872⟩, ⟨144444466, 0⟩, ⟨186276274, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117Chunk01_first : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117Chunk01_second : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117Chunk01_third : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117Chunk01_fourth : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117Chunk01_fifth : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0117 : List (SampleRow 5) :=
  w150D5Samples0117Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117_first {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117_second {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117_third {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0117_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
