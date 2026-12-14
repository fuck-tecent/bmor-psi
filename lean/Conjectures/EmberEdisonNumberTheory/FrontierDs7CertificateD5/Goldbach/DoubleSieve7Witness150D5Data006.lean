import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data006 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0151Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7116, 7652, 8088, 9914, 10430], 12⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 21384654⟩, ⟨48000026, 0⟩, ⟨30615368, 0⟩⟩⟩,
  ⟨⟨![6705, 7515, 8096, 10100, 10784], 12⟩, ⟨⟨4615350, 0⟩, ⟨0, 0⟩, ⟨0, 11846192⟩, ⟨40000026, 0⟩, ⟨19987162, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151Chunk01_first : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151Chunk01_second : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151Chunk01_third : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151Chunk01_fourth : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151Chunk01_fifth : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0151 : List (SampleRow 5) :=
  w150D5Samples0151Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151_first {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151_second {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151_third {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0151_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0152Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4128, 4896, 5400, 7184, 7192], 8⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 2307730⟩, ⟨32000026, 0⟩, ⟨9358956, 0⟩⟩⟩,
  ⟨⟨![4054, 4866, 5400, 7192, 7288], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨153816, 0⟩, ⟨23333360, 0⟩, ⟨16061946, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152Chunk01_first : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152Chunk01_second : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152Chunk01_third : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152Chunk01_fourth : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152Chunk01_fifth : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0152 : List (SampleRow 5) :=
  w150D5Samples0152Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152_first {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152_second {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152_third {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0152_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0153Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9912, 11224, 12136, 15224, 16304], 18⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨16000026, 0⟩, ⟨19987162, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153Chunk01_first : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153Chunk01_second : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153Chunk01_third : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153Chunk01_fourth : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153Chunk01_fifth : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0153 : List (SampleRow 5) :=
  w150D5Samples0153Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153_first {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153_second {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153_third {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0153_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0154Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6144, 7328, 8088, 10736, 10904], 12⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9692338⟩, ⟨16000026, 0⟩, ⟨27372204, 0⟩⟩⟩,
  ⟨⟨![4116, 4892, 5400, 7184, 7208], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307724⟩, ⟨16000026, 0⟩, ⟨9358956, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154Chunk01_first : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154Chunk01_second : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154Chunk01_third : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154Chunk01_fourth : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154Chunk01_fifth : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0154 : List (SampleRow 5) :=
  w150D5Samples0154Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154_first {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154_second {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154_third {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0154_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0155Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6126, 7322, 8096, 10784, 10872], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 153876⟩, ⟨16000026, 0⟩, ⟨16743998, 0⟩⟩⟩,
  ⟨⟨![5070, 5682, 6740, 8776, 9732], 10⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9384646⟩, ⟨23333360, 0⟩, ⟨26690152, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155Chunk01_first : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155Chunk01_second : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155Chunk01_third : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155Chunk01_fourth : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155Chunk01_fifth : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0155 : List (SampleRow 5) :=
  w150D5Samples0155Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155_first {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155_second {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155_third {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0155_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0156Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5927, 6837, 8096, 10784, 11556], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨153816, 0⟩, ⟨23333360, 0⟩, ⟨16061946, 0⟩⟩⟩,
  ⟨⟨![3852, 4872, 5392, 6776, 7908], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨153816, 0⟩, ⟨15333360, 0⟩, ⟨17311946, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156Chunk01_first : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156Chunk01_second : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156Chunk01_third : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156Chunk01_fourth : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156Chunk01_fifth : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0156 : List (SampleRow 5) :=
  w150D5Samples0156Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156_first {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156_second {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156_third {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0156_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0157Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6684, 7256, 8088, 9850, 11322], 12⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨16000026, 0⟩, ⟨19987162, 0⟩⟩⟩,
  ⟨⟨![6328, 7124, 8088, 10318, 11342], 12⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9692338⟩, ⟨16000026, 0⟩, ⟨27372204, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157Chunk01_first : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157Chunk01_second : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157Chunk01_third : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157Chunk01_fourth : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157Chunk01_fifth : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0157 : List (SampleRow 5) :=
  w150D5Samples0157Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157_first {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157_second {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157_third {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0157_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0158Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6378, 7358, 8088, 9646, 11730], 12⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307724⟩, ⟨8000026, 0⟩, ⟨10608956, 0⟩⟩⟩,
  ⟨⟨![7046, 8658, 9436, 11482, 13778], 14⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 153876⟩, ⟨8000026, 0⟩, ⟨17993998, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158Chunk01_first : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158Chunk01_second : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158Chunk01_third : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158Chunk01_fourth : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158Chunk01_fifth : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0158 : List (SampleRow 5) :=
  w150D5Samples0158Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158_first {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158_second {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158_third {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0158_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0159Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4504, 4524, 5392, 6298, 8082], 8⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230738, 0⟩, ⟨26, 0⟩, ⟨1230750, 0⟩⟩⟩,
  ⟨⟨![4484, 4504, 5392, 6318, 8102], 8⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨9384586, 0⟩, ⟨26, 0⟩, ⟨8615792, 0⟩⟩⟩,
  ⟨⟨![3954, 4158, 5392, 6980, 8316], 8⟩, ⟨⟨10923050, 0⟩, ⟨0, 0⟩, ⟨0, 7076954⟩, ⟨23333360, 0⟩, ⟨26690152, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk01_first : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk01_second : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk01_third : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk01_fourth : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk01_fifth : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0159Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4255, 4557, 6072, 8088, 9428], 9⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨2461508, 0⟩, ⟨23333360, 0⟩, ⟨16061946, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk02_first : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk02_second : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk02_third : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk02_fourth : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159Chunk02_fifth : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0159 : List (SampleRow 5) :=
  w150D5Samples0159Chunk01 ++ w150D5Samples0159Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159_first {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_first, w150D5Samples0159Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159_second {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_second, w150D5Samples0159Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159_third {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_third, w150D5Samples0159Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_fourth, w150D5Samples0159Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0159_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_fifth, w150D5Samples0159Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0160Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6772, 8056, 9436, 11492, 14644], 14⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨2461508, 0⟩, ⟨15333360, 0⟩, ⟨17311946, 0⟩⟩⟩,
  ⟨⟨![6176, 6440, 8088, 9676, 12820], 12⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨11999970, 0⟩, ⟨7333360, 0⟩, ⟨7933740, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160Chunk01_first : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160Chunk01_second : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160Chunk01_third : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160Chunk01_fourth : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160Chunk01_fifth : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0160 : List (SampleRow 5) :=
  w150D5Samples0160Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160_first {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160_second {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160_third {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0160_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0161Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6084, 7348, 8088, 9472, 12208], 12⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨2153816, 0⟩, ⟨8000026, 0⟩, ⟨17993998, 0⟩⟩⟩,
  ⟨⟨![5570, 5630, 6740, 7880, 10180], 10⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨11692278, 0⟩, ⟨26, 0⟩, ⟨8615792, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161Chunk01_first : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161Chunk01_second : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161Chunk01_third : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161Chunk01_fourth : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161Chunk01_fifth : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0161 : List (SampleRow 5) :=
  w150D5Samples0161Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161_first {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161_second {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161_third {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0161_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0162Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5686, 6114, 8088, 9860, 13452], 12⟩, ⟨⟨2307664, 0⟩, ⟨0, 0⟩, ⟨12615354, 0⟩, ⟨7333360, 0⟩, ⟨7933742, 0⟩⟩⟩,
  ⟨⟨![4255, 4557, 6072, 7376, 10140], 9⟩, ⟨⟨2307664, 0⟩, ⟨0, 0⟩, ⟨6461510, 0⟩, ⟨7333360, 0⟩, ⟨21075620, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162Chunk01_first : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162Chunk01_second : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162Chunk01_third : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162Chunk01_fourth : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162Chunk01_fifth : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0162 : List (SampleRow 5) :=
  w150D5Samples0162Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162_first {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162_second {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162_third {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0162_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0163Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5600, 5856, 8088, 9688, 13968], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923046, 0⟩, ⟨7333360, 0⟩, ⟨21075620, 0⟩⟩⟩,
  ⟨⟨![3676, 3732, 5392, 6344, 9656], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923046, 0⟩, ⟨0, 666640⟩, ⟨21075620, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163Chunk01_first : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163Chunk01_second : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163Chunk01_third : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163Chunk01_fourth : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163Chunk01_fifth : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0163 : List (SampleRow 5) :=
  w150D5Samples0163Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163_first {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163_second {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163_third {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0163_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0164Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7082, 8478, 9440, 12668, 12732], 14⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩,
  ⟨⟨![6114, 7318, 8088, 10820, 10860], 12⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2153822, 0⟩, ⟨26, 0⟩, ⟨16743998, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164Chunk01_first : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164Chunk01_second : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164Chunk01_third : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164Chunk01_fourth : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164Chunk01_fifth : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0164 : List (SampleRow 5) :=
  w150D5Samples0164Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164_first {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164_second {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164_third {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0164_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0165Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7876, 9036, 10784, 14496, 15408], 16⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165Chunk01_first : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165Chunk01_second : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165Chunk01_third : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165Chunk01_fourth : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165Chunk01_fifth : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0165 : List (SampleRow 5) :=
  w150D5Samples0165Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165_first {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165_second {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165_third {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0165_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0166Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5660, 6036, 8088, 10872, 12544], 12⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩,
  ⟨⟨![5750, 6306, 8088, 11310, 11746], 12⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166Chunk01_first : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166Chunk01_second : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166Chunk01_third : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166Chunk01_fourth : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166Chunk01_fifth : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0166 : List (SampleRow 5) :=
  w150D5Samples0166Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166_first {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166_second {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166_third {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0166_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0167Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3736, 3912, 5392, 7472, 8288], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩,
  ⟨⟨![3183, 3261, 3787, 3865, 3904], 5⟩, ⟨⟨13846118, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000044, 0⟩, ⟨53115382, 0⟩⟩⟩,
  ⟨⟨![3183, 3261, 3735, 3813, 4008], 5⟩, ⟨⟨13846118, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨40000040, 0⟩, ⟨48499994, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk01_first : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk01_second : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk01_third : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk01_fourth : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk01_fifth : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0167Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5046, 5202, 5692, 6132, 6728], 8⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333374, 0⟩, ⟨34346148, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk02_first : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk02_second : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk02_third : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk02_fourth : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167Chunk02_fifth : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0167 : List (SampleRow 5) :=
  w150D5Samples0167Chunk01 ++ w150D5Samples0167Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167_first {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_first, w150D5Samples0167Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167_second {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_second, w150D5Samples0167Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167_third {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_third, w150D5Samples0167Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_fourth, w150D5Samples0167Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0167_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_fifth, w150D5Samples0167Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0168Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7275, 7705, 8598, 9098, 10524], 12⟩, ⟨⟨4615350, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666708, 0⟩, ⟨20192302, 0⟩⟩⟩,
  ⟨⟨![7062, 7634, 8574, 9058, 10872], 12⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 9538484⟩, ⟨10666708, 0⟩, ⟨20192302, 0⟩⟩⟩,
  ⟨⟨![3093, 3399, 4563, 4665, 5880], 6⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 14153868⟩, ⟨10666708, 0⟩, ⟨21965806, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168Chunk01_first : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168Chunk01_second : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168Chunk01_third : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168Chunk01_fourth : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168Chunk01_fifth : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0168 : List (SampleRow 5) :=
  w150D5Samples0168Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168_first {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168_second {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168_third {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0168_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0169Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2940, 3654, 4410, 4614, 5982], 6⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 4615406⟩, ⟨5333374, 0⟩, ⟨11869652, 0⟩⟩⟩,
  ⟨⟨![5195, 5493, 6379, 6827, 8506], 9⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 9538484⟩, ⟨10666708, 0⟩, ⟨20192302, 0⟩⟩⟩,
  ⟨⟨![7074, 8188, 9048, 9724, 12766], 13⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333374, 0⟩, ⟨10096148, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169Chunk01_first : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169Chunk01_second : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169Chunk01_third : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169Chunk01_fourth : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169Chunk01_fifth : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0169 : List (SampleRow 5) :=
  w150D5Samples0169Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169_first {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169_second {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169_third {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0169_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0170Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7089, 7387, 8195, 8659, 11870], 12⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨40, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2603, 2705, 3743, 3845, 5104], 5⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 14153868⟩, ⟨10666708, 0⟩, ⟨21965806, 0⟩⟩⟩,
  ⟨⟨![2552, 2654, 3743, 3896, 5155], 5⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 12846174⟩, ⟨17111152, 0⟩, ⟨31646148, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk01_first : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk01_second : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk01_third : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk01_fourth : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk01_fifth : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0170Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2450, 2552, 3845, 3896, 5257], 5⟩, ⟨⟨12615358, 0⟩, ⟨0, 0⟩, ⟨0, 11538480⟩, ⟨23555596, 0⟩, ⟨41326490, 0⟩⟩⟩,
  ⟨⟨![3464, 4178, 5060, 5264, 7234], 7⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 4615406⟩, ⟨5333374, 0⟩, ⟨11869652, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk02_first : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk02_second : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk02_third : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk02_fourth : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170Chunk02_fifth : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0170 : List (SampleRow 5) :=
  w150D5Samples0170Chunk01 ++ w150D5Samples0170Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170_first {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_first, w150D5Samples0170Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170_second {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_second, w150D5Samples0170Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170_third {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_third, w150D5Samples0170Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_fourth, w150D5Samples0170Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0170_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_fifth, w150D5Samples0170Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0171Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5331, 6477, 7713, 8416, 11663], 11⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 3307712⟩, ⟨11777818, 0⟩, ⟨21549994, 0⟩⟩⟩,
  ⟨⟨![2855, 3263, 4427, 4580, 6475], 6⟩, ⟨⟨7999974, 0⟩, ⟨0, 0⟩, ⟨0, 2000018⟩, ⟨18222262, 0⟩, ⟨31230336, 0⟩⟩⟩,
  ⟨⟨![2654, 2858, 3539, 3641, 5308], 5⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923056, 0⟩, ⟨40, 0⟩, ⟨1773498, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171Chunk01_first : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171Chunk01_second : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171Chunk01_third : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171Chunk01_fourth : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171Chunk01_fifth : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0171 : List (SampleRow 5) :=
  w150D5Samples0171Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171_first {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171_second {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171_third {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0171_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0172Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6655, 7291, 8963, 9792, 14099], 13⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨6230750, 0⟩, ⟨6444484, 0⟩, ⟨11453840, 0⟩⟩⟩,
  ⟨⟨![3464, 3770, 5009, 5264, 7693], 7⟩, ⟨⟨3384590, 0⟩, ⟨0, 0⟩, ⟨7538444, 0⟩, ⟨12888928, 0⟩, ⟨21134182, 0⟩⟩⟩,
  ⟨⟨![5086, 6302, 6910, 7366, 10336], 10⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333374, 0⟩, ⟨10096148, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172Chunk01_first : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172Chunk01_second : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172Chunk01_third : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172Chunk01_fourth : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172Chunk01_fifth : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0172 : List (SampleRow 5) :=
  w150D5Samples0172Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172_first {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172_second {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172_third {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0172_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0173Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4418, 5650, 6108, 6784, 9440], 9⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777818, 0⟩, ⟨19776490, 0⟩⟩⟩,
  ⟨⟨![8085, 9167, 10231, 10601, 15916], 15⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨40, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173Chunk01_first : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173Chunk01_second : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173Chunk01_third : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173Chunk01_fourth : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173Chunk01_fifth : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0173 : List (SampleRow 5) :=
  w150D5Samples0173Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173_first {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173_second {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173_third {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0173_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0174Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6304, 7128, 8136, 8742, 12890], 12⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨10846134, 0⟩, ⟨6444484, 0⟩, ⟨9680336, 0⟩⟩⟩,
  ⟨⟨![5935, 6861, 8144, 8836, 13424], 12⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨6846134, 0⟩, ⟨6444484, 0⟩, ⟨11453840, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174Chunk01_first : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174Chunk01_second : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174Chunk01_third : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174Chunk01_fourth : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174Chunk01_fifth : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0174 : List (SampleRow 5) :=
  w150D5Samples0174Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174_first {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174_second {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174_third {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0174_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0175Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8311, 9429, 11840, 12520, 19100], 17⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨4153828, 0⟩, ⟨12888928, 0⟩, ⟨21134182, 0⟩⟩⟩,
  ⟨⟨![4104, 4888, 5424, 5440, 8944], 8⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨14153824, 0⟩, ⟨40, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175Chunk01_first : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175Chunk01_second : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175Chunk01_third : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175Chunk01_fourth : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175Chunk01_fifth : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0175 : List (SampleRow 5) :=
  w150D5Samples0175Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175_first {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175_second {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175_third {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0175_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0176Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5094, 6098, 6776, 6840, 11192], 10⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨11461518, 0⟩, ⟨6444484, 0⟩, ⟨9680336, 0⟩⟩⟩,
  ⟨⟨![6102, 7314, 8132, 8156, 13496], 12⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨8769212, 0⟩, ⟨12888928, 0⟩, ⟨19360678, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176Chunk01_first : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176Chunk01_second : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176Chunk01_third : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176Chunk01_fourth : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176Chunk01_fifth : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0176 : List (SampleRow 5) :=
  w150D5Samples0176Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176_first {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176_second {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176_third {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0176_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0177Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7732, 8604, 11116, 11660, 18488], 16⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923056, 0⟩, ⟨12888928, 0⟩, ⟨21134182, 0⟩⟩⟩,
  ⟨⟨![4062, 4874, 5412, 5420, 9032], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨7538440, 0⟩, ⟨12888928, 0⟩, ⟨19360678, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177Chunk01_first : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177Chunk01_second : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177Chunk01_third : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177Chunk01_fourth : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177Chunk01_fifth : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0177 : List (SampleRow 5) :=
  w150D5Samples0177Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177_first {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177_second {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177_third {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0177_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0178Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3729, 3891, 5502, 5916, 9762], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923056, 0⟩, ⟨4888928, 0⟩, ⟨21134182, 0⟩⟩⟩,
  ⟨⟨![4005, 4719, 6084, 6894, 7098], 8⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 2307726⟩, ⟨37333368, 0⟩, ⟨5861104, 0⟩⟩⟩,
  ⟨⟨![5424, 5768, 6336, 7310, 7562], 9⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333368, 0⟩, ⟨28307684, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178Chunk01_first : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178Chunk01_second : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178Chunk01_third : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178Chunk01_fourth : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178Chunk01_fifth : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0178 : List (SampleRow 5) :=
  w150D5Samples0178Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178_first {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178_second {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178_third {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0178_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
