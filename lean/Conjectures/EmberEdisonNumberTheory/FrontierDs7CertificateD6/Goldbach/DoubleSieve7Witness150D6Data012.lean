import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data012 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0337Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10884, 11522, 12606, 13788, 14832, 15568], 22⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 86769320⟩, ⟨73555680, 0⟩, ⟨97040100, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337Chunk01_first : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337Chunk01_second : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337Chunk01_third : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337Chunk01_fourth : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337Chunk01_fifth : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0337 : List (SampleRow 6) :=
  w150D6Samples0337Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337_first {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337_second {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337_third {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0337_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0338Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13132, 13658, 14710, 16692, 17524, 17884], 26⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 87615474⟩, ⟨80000124, 0⟩, ⟨99335400, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338Chunk01_first : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338Chunk01_second : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338Chunk01_third : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338Chunk01_fourth : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338Chunk01_fifth : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0338 : List (SampleRow 6) :=
  w150D6Samples0338Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338_first {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338_second {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338_third {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0338_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0339Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12210, 12286, 13834, 14654, 16184, 17232], 24⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85923166⟩, ⟨67111236, 0⟩, ⟨94744800, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339Chunk01_first : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339Chunk01_second : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339Chunk01_third : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339Chunk01_fourth : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339Chunk01_fifth : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0339 : List (SampleRow 6) :=
  w150D6Samples0339Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339_first {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339_second {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339_third {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0339_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0340Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10686, 10742, 10798, 11674, 13488, 14612], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85077012⟩, ⟨60666792, 0⟩, ⟨92449500, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340Chunk01_first : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340Chunk01_second : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340Chunk01_third : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340Chunk01_fourth : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340Chunk01_fifth : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0340 : List (SampleRow 6) :=
  w150D6Samples0340Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340_first {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340_second {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340_third {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0340_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0341Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8814, 9600, 10716, 11322, 12132, 12216], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 90230858⟩, ⟨63333458, 0⟩, ⟨102335828, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341Chunk01_first : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341Chunk01_second : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341Chunk01_third : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341Chunk01_fourth : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341Chunk01_fifth : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0341 : List (SampleRow 6) :=
  w150D6Samples0341Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341_first {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341_second {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341_third {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0341_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0342Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13282, 14312, 15964, 16994, 18192, 18456], 27⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 89384704⟩, ⟨56889014, 0⟩, ⟨100040528, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342Chunk01_first : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342Chunk01_second : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342Chunk01_third : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342Chunk01_fourth : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342Chunk01_fifth : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0342 : List (SampleRow 6) :=
  w150D6Samples0342Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342_first {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342_second {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342_third {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0342_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0343Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8964, 9540, 10596, 11352, 12132, 12216], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 90230858⟩, ⟨63333458, 0⟩, ⟨102335828, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343Chunk01_first : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343Chunk01_second : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343Chunk01_third : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343Chunk01_fourth : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343Chunk01_fifth : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0343 : List (SampleRow 6) :=
  w150D6Samples0343Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343_first {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343_second {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343_third {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0343_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0344Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8092, 8172, 9724, 9804, 10784, 11024], 16⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 88538550⟩, ⟨50444570, 0⟩, ⟨97745228, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344Chunk01_first : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344Chunk01_second : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344Chunk01_third : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344Chunk01_fourth : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344Chunk01_fifth : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0344 : List (SampleRow 6) :=
  w150D6Samples0344Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344_first {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344_second {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344_third {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0344_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0345Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5540, 5580, 5600, 5640, 6740, 6900], 10⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 87692396⟩, ⟨44000126, 0⟩, ⟨95449928, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345Chunk01_first : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345Chunk01_second : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345Chunk01_third : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345Chunk01_fourth : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345Chunk01_fifth : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0345 : List (SampleRow 6) :=
  w150D6Samples0345Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345_first {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345_second {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345_third {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0345_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0346Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8104, 8264, 9784, 9816, 10784, 10848], 16⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92846242⟩, ⟨46666792, 0⟩, ⟨105336256, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346Chunk01_first : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346Chunk01_second : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346Chunk01_third : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346Chunk01_fourth : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346Chunk01_fifth : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0346 : List (SampleRow 6) :=
  w150D6Samples0346Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346_first {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346_second {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346_third {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0346_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0347Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10190, 10294, 12178, 12282, 13472, 13584], 20⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92000088⟩, ⟨40222348, 0⟩, ⟨103040956, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347Chunk01_first : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347Chunk01_second : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347Chunk01_third : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347Chunk01_fourth : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347Chunk01_fifth : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0347 : List (SampleRow 6) :=
  w150D6Samples0347Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347_first {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347_second {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347_third {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0347_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0348Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8200, 8232, 9688, 9848, 10784, 10848], 16⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92846242⟩, ⟨46666792, 0⟩, ⟨105336256, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348Chunk01_first : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348Chunk01_second : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348Chunk01_third : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348Chunk01_fourth : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348Chunk01_fifth : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0348 : List (SampleRow 6) :=
  w150D6Samples0348Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348_first {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348_second {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348_third {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0348_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0349Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11292, 11340, 13338, 13386, 14820, 15024], 22⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 91153934⟩, ⟨33777904, 0⟩, ⟨100745656, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349Chunk01_first : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349Chunk01_second : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349Chunk01_third : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349Chunk01_fourth : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349Chunk01_fifth : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0349 : List (SampleRow 6) :=
  w150D6Samples0349Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349_first {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349_second {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349_third {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0349_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0350Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5560, 5580, 5610, 5630, 6740, 6880], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 90307780⟩, ⟨27333460, 0⟩, ⟨98450356, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk01_first : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk01_second : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk01_third : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk01_fourth : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk01_fifth : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0350Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5546, 5630, 5646, 5662, 6740, 6776], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 95461626⟩, ⟨30000126, 0⟩, ⟨108336684, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk02_first : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk02_second : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk02_third : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk02_fourth : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350Chunk02_fifth : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0350 : List (SampleRow 6) :=
  w150D6Samples0350Chunk01 ++ w150D6Samples0350Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350_first {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_first, w150D6Samples0350Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350_second {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_second, w150D6Samples0350Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350_third {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_third, w150D6Samples0350Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_fourth, w150D6Samples0350Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0350_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_fifth, w150D6Samples0350Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0351Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7238, 7294, 7318, 7374, 8756, 8820], 13⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 94615472⟩, ⟨23555682, 0⟩, ⟨106041384, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351Chunk01_first : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351Chunk01_second : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351Chunk01_third : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351Chunk01_fourth : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351Chunk01_fifth : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0351 : List (SampleRow 6) :=
  w150D6Samples0351Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351_first {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351_second {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351_third {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0351_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0352Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5580, 5596, 5612, 5696, 6740, 6776], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 95461626⟩, ⟨30000126, 0⟩, ⟨108336684, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352Chunk01_first : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352Chunk01_second : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352Chunk01_third : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352Chunk01_fourth : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352Chunk01_fifth : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0352 : List (SampleRow 6) :=
  w150D6Samples0352Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352_first {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352_second {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352_third {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0352_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0353Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7814, 7842, 7888, 7916, 9428, 9512], 14⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 93769318⟩, ⟨17111238, 0⟩, ⟨103746084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353Chunk01_first : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353Chunk01_second : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353Chunk01_third : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353Chunk01_fourth : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353Chunk01_fifth : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0353 : List (SampleRow 6) :=
  w150D6Samples0353Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353_first {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353_second {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353_third {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0353_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0354Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7263, 7287, 7299, 7323, 8756, 8872], 13⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 92923164⟩, ⟨10666794, 0⟩, ⟨101450784, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354Chunk01_first : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354Chunk01_second : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354Chunk01_third : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354Chunk01_fourth : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354Chunk01_fifth : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0354 : List (SampleRow 6) :=
  w150D6Samples0354Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354_first {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354_second {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354_third {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0354_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0355Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4696, 5036, 5240, 5648, 6740, 8640], 10⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 93846256⟩, ⟨162666770, 0⟩, ⟨95348640, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk01_first : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk01_second : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk01_third : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk01_fourth : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk01_fifth : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0355Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4798, 4934, 5138, 5546, 6740, 8844], 10⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 104000102⟩, ⟨180000104, 0⟩, ⟨104699922, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk02_first : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk02_second : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk02_third : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk02_fourth : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355Chunk02_fifth : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0355 : List (SampleRow 6) :=
  w150D6Samples0355Chunk01 ++ w150D6Samples0355Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355_first {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_first, w150D6Samples0355Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355_second {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_second, w150D6Samples0355Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355_third {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_third, w150D6Samples0355Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_fourth, w150D6Samples0355Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0355_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_fifth, w150D6Samples0355Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0356Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4798, 5002, 5308, 5716, 6740, 8436], 10⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 83692410⟩, ⟨145333436, 0⟩, ⟨85997358, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356Chunk01_first : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356Chunk01_second : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356Chunk01_third : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356Chunk01_fourth : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356Chunk01_fifth : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0356 : List (SampleRow 6) :=
  w150D6Samples0356Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356_first {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356_second {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356_third {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0356_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0357Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7934, 8282, 8456, 9216, 10784, 12928], 16⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 73538564⟩, ⟨128000102, 0⟩, ⟨76646076, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357Chunk01_first : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357Chunk01_second : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357Chunk01_third : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357Chunk01_fourth : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357Chunk01_fifth : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0357 : List (SampleRow 6) :=
  w150D6Samples0357Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357_first {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357_second {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357_third {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0357_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0358Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10094, 10626, 10892, 11060, 13480, 15848], 20⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 63384718⟩, ⟨110666768, 0⟩, ⟨67294794, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358Chunk01_first : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358Chunk01_second : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358Chunk01_third : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358Chunk01_fourth : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358Chunk01_fifth : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0358 : List (SampleRow 6) :=
  w150D6Samples0358Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358_first {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358_second {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358_third {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0358_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0359Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6536, 6872, 7176, 7784, 9448, 12584], 14⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 77641126⟩, ⟨176000104, 0⟩, ⟨80802486, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359Chunk01_first : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359Chunk01_second : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359Chunk01_third : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359Chunk01_fourth : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359Chunk01_fifth : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0359 : List (SampleRow 6) :=
  w150D6Samples0359Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359_first {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359_second {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359_third {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0359_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0360Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7485, 7863, 8946, 9518, 10784, 13004], 16⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 92923178⟩, ⟨128666770, 0⟩, ⟨95641376, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360Chunk01_first : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360Chunk01_second : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360Chunk01_third : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360Chunk01_fourth : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360Chunk01_fifth : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0360 : List (SampleRow 6) :=
  w150D6Samples0360Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360_first {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360_second {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360_third {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0360_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0361Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7495, 7893, 8570, 9366, 10784, 13492], 16⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 88615486⟩, ⟨128666770, 0⟩, ⟨89884538, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361Chunk01_first : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361Chunk01_second : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361Chunk01_third : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361Chunk01_fourth : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361Chunk01_fifth : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0361 : List (SampleRow 6) :=
  w150D6Samples0361Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361_first {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361_second {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361_third {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0361_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0362Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8621, 9163, 9858, 10654, 12132, 14372], 18⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 82769332⟩, ⟨111333436, 0⟩, ⟨86290094, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362Chunk01_first : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362Chunk01_second : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362Chunk01_third : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362Chunk01_fourth : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362Chunk01_fifth : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0362 : List (SampleRow 6) :=
  w150D6Samples0362Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362_first {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362_second {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362_third {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0362_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0363Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11631, 12337, 12810, 14094, 16176, 19352], 24⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 78461640⟩, ⟨111333436, 0⟩, ⟨80533256, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363Chunk01_first : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363Chunk01_second : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363Chunk01_third : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363Chunk01_fourth : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363Chunk01_fifth : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0363 : List (SampleRow 6) :=
  w150D6Samples0363Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363_first {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363_second {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363_third {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0363_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0364Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7719, 8445, 9008, 9048, 10784, 12596], 16⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 72615486⟩, ⟨94000102, 0⟩, ⟨76938812, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364Chunk01_first : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364Chunk01_second : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364Chunk01_third : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364Chunk01_fourth : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364Chunk01_fifth : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0364 : List (SampleRow 6) :=
  w150D6Samples0364Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364_first {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364_second {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364_third {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0364_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0365Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11661, 12735, 13392, 13512, 16176, 18924], 24⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 68307794⟩, ⟨94000102, 0⟩, ⟨71181974, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365Chunk01_first : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365Chunk01_second : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365Chunk01_third : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365Chunk01_fourth : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365Chunk01_fifth : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0365 : List (SampleRow 6) :=
  w150D6Samples0365Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365_first {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365_second {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365_third {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0365_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0366Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4652, 5028, 5212, 6324, 6740, 8044], 10⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 92000100⟩, ⟨94666770, 0⟩, ⟨95934112, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366Chunk01_first : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366Chunk01_second : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366Chunk01_third : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366Chunk01_fourth : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366Chunk01_fifth : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0366 : List (SampleRow 6) :=
  w150D6Samples0366Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366_first {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366_second {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366_third {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0366_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0367Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9334, 10140, 10668, 12260, 13480, 16118], 20⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 87692408⟩, ⟨94666770, 0⟩, ⟨90177274, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367Chunk01_first : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367Chunk01_second : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367Chunk01_third : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367Chunk01_fourth : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367Chunk01_fifth : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0367 : List (SampleRow 6) :=
  w150D6Samples0367Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367_first {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367_second {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367_third {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0367_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0368Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10398, 11348, 11428, 13264, 14828, 17934], 22⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 83384716⟩, ⟨94666770, 0⟩, ⟨84420436, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368Chunk01_first : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368Chunk01_second : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368Chunk01_third : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368Chunk01_fourth : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368Chunk01_fifth : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0368 : List (SampleRow 6) :=
  w150D6Samples0368Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368_first {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368_second {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368_third {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0368_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0369Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4590, 5520, 5620, 5660, 6740, 7870], 10⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 77538562⟩, ⟨77333436, 0⟩, ⟨80825992, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369Chunk01_first : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369Chunk01_second : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369Chunk01_third : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369Chunk01_fourth : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369Chunk01_fifth : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0369 : List (SampleRow 6) :=
  w150D6Samples0369Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369_first {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369_second {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369_third {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0369_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0370Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6474, 7752, 7812, 7892, 9436, 11034], 14⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 73230870⟩, ⟨77333436, 0⟩, ⟨75069154, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370Chunk01_first : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370Chunk01_second : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370Chunk01_third : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370Chunk01_fourth : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370Chunk01_fifth : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0370 : List (SampleRow 6) :=
  w150D6Samples0370Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370_first {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370_second {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370_third {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0370_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
