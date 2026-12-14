import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D4Data002 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0022Chunk01 : List (SampleRow 4) := [
  ⟨⟨![6040, 6740, 7236, 15984], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩,
  ⟨⟨![4760, 6068, 6630, 14942], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩,
  ⟨⟨![3966, 5392, 5726, 13716], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩,
  ⟨⟨![3786, 5392, 5546, 14076], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩,
  ⟨⟨![2772, 4044, 4092, 10692], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk01_first : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk01_second : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk01_third : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk01_fourth : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk01_fifth : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0022Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2636, 2700, 3596, 5468], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8000006, 0⟩, ⟨3525634, 0⟩⟩⟩,
  ⟨⟨![3344, 4048, 5392, 8816], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8000006, 0⟩, ⟨3525634, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk02_first : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk02_second : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk02_third : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk02_fourth : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022Chunk02_fifth : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0022 : List (SampleRow 4) :=
  w150D4Samples0022Chunk01 ++ w150D4Samples0022Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022_first {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_first, w150D4Samples0022Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022_second {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_second, w150D4Samples0022Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022_third {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_third, w150D4Samples0022Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_fourth, w150D4Samples0022Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0022_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_fifth, w150D4Samples0022Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0023Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4688, 5392, 6736, 11984], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨8000006, 0⟩, ⟨9378200, 0⟩⟩⟩,
  ⟨⟨![3982, 5392, 6622, 12804], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2846, 4044, 4826, 9884], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4588, 4720, 6348, 9544], 7⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩,
  ⟨⟨![4432, 5392, 7248, 11728], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk01_first : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk01_second : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk01_third : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk01_fourth : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk01_fifth : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0023Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3764, 4044, 5888, 7904], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![4816, 5392, 7704, 10888], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk02_first : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk02_second : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk02_third : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk02_fourth : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023Chunk02_fifth : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0023 : List (SampleRow 4) :=
  w150D4Samples0023Chunk01 ++ w150D4Samples0023Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023_first {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_first, w150D4Samples0023Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023_second {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_second, w150D4Samples0023Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023_third {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_third, w150D4Samples0023Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_fourth, w150D4Samples0023Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0023_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_fifth, w150D4Samples0023Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0024Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4880, 5392, 7712, 10816], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![4204, 5392, 7704, 11500], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩,
  ⟨⟨![3860, 4044, 6596, 7100], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![5904, 6740, 10652, 12704], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![4028, 5392, 8492, 10888], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk01_first : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk01_second : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk01_third : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk01_fourth : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk01_fifth : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0024Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4072, 5392, 8520, 10816], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![2912, 4044, 6260, 8384], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk02_first : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk02_second : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk02_third : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk02_fourth : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024Chunk02_fifth : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0024 : List (SampleRow 4) :=
  w150D4Samples0024Chunk01 ++ w150D4Samples0024Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024_first {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_first, w150D4Samples0024Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024_second {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_second, w150D4Samples0024Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024_third {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_third, w150D4Samples0024Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_fourth, w150D4Samples0024Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0024_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_fifth, w150D4Samples0024Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0025Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3776, 4048, 6760, 7016], 6⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692302, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5060, 5392, 8968, 9380], 8⟩, ⟨⟨12692302, 0⟩, ⟨16000000, 0⟩, ⟨12692300, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3164, 4048, 6760, 7628], 6⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692302, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5164, 6740, 11208, 12888], 10⟩, ⟨⟨12692302, 0⟩, ⟨16000000, 0⟩, ⟨12692300, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2744, 4044, 6704, 8108], 6⟩, ⟨⟨3153840, 0⟩, ⟨0, 0⟩, ⟨3153842, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk01_first : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk01_second : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk01_third : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk01_fourth : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk01_fifth : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0025Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4888, 5392, 9178, 9342], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4072, 5392, 9312, 10024], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk02_first : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk02_second : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk02_third : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk02_fourth : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025Chunk02_fifth : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0025 : List (SampleRow 4) :=
  w150D4Samples0025Chunk01 ++ w150D4Samples0025Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025_first {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_first, w150D4Samples0025Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025_second {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_second, w150D4Samples0025Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025_third {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_third, w150D4Samples0025Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_fourth, w150D4Samples0025Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0025_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_fifth, w150D4Samples0025Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0026Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2876, 4044, 7270, 7410], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3662, 4284, 4520, 9134], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333344, 0⟩, ⟨10442308, 0⟩⟩⟩,
  ⟨⟨![5498, 7094, 7387, 16021], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩,
  ⟨⟨![4426, 6353, 6736, 14885], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩,
  ⟨⟨![3347, 4834, 4989, 12030], 7⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk01_first : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk01_second : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk01_third : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk01_fourth : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk01_fifth : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0026Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3257, 4789, 4854, 12300], 7⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩,
  ⟨⟨![1840, 2712, 2728, 7120], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩,
  ⟨⟨![2544, 3048, 3504, 5304], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨14666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![5066, 5862, 6986, 10886], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666676, 0⟩, ⟨2487178, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk02_first : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk02_second : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk02_third : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk02_fourth : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026Chunk02_fifth : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0026 : List (SampleRow 4) :=
  w150D4Samples0026Chunk01 ++ w150D4Samples0026Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026_first {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_first, w150D4Samples0026Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026_second {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_second, w150D4Samples0026Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026_third {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_third, w150D4Samples0026Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_fourth, w150D4Samples0026Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0026_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_fifth, w150D4Samples0026Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0027Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4346, 5848, 6964, 11642], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![3458, 4276, 4936, 8930], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666676, 0⟩, ⟨9378204, 0⟩⟩⟩,
  ⟨⟨![2899, 4219, 4879, 9603], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨1057692, 0⟩⟩⟩,
  ⟨⟨![1877, 2757, 3197, 6569], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨1057692, 0⟩⟩⟩,
  ⟨⟨![3756, 4512, 5436, 7896], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6666676, 0⟩, ⟨2487178, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk01_first : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk01_second : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk01_third : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk01_fourth : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk01_fifth : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0027Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6136, 7216, 9060, 13588], 10⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![4204, 5848, 7248, 11500], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![2580, 3084, 3996, 4740], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk02_first : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk02_second : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk02_third : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk02_fourth : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027Chunk02_fifth : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0027 : List (SampleRow 4) :=
  w150D4Samples0027Chunk01 ++ w150D4Samples0027Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027_first {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_first, w150D4Samples0027Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027_second {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_second, w150D4Samples0027Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027_third {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_third, w150D4Samples0027Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_fourth, w150D4Samples0027Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0027_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_fifth, w150D4Samples0027Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0028Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4356, 6066, 7800, 10578], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![6236, 7254, 9776, 12734], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![6532, 8746, 11628, 16294], 12⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![3656, 4060, 5780, 8104], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4000, 5824, 7680, 11296], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk01_first : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk01_second : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk01_third : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk01_fourth : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk01_fifth : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0028Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2562, 3066, 4347, 4425], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3792, 4548, 6528, 6732], 6⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692306, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk02_first : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk02_second : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk02_third : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk02_fourth : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028Chunk02_fifth : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0028 : List (SampleRow 4) :=
  w150D4Samples0028Chunk01 ++ w150D4Samples0028Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028_first {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_first, w150D4Samples0028Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028_second {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_second, w150D4Samples0028Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028_third {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_third, w150D4Samples0028Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_fourth, w150D4Samples0028Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0028_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_fifth, w150D4Samples0028Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0029Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4908, 5994, 8634, 9264], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538458, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5108, 5694, 8570, 9428], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1926, 3042, 4260, 5172], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6666676, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![2940, 4392, 6288, 7980], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![3168, 4512, 6492, 7428], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538458, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk01_first : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk01_second : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk01_third : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk01_fourth : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk01_fifth : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0029Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6834, 8402, 12728, 15236], 12⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3938, 5602, 8402, 10858], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk02_first : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk02_second : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk02_third : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk02_fourth : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029Chunk02_fifth : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0029 : List (SampleRow 4) :=
  w150D4Samples0029Chunk01 ++ w150D4Samples0029Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029_first {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_first, w150D4Samples0029Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029_second {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_second, w150D4Samples0029Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029_third {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_third, w150D4Samples0029Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_fourth, w150D4Samples0029Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0029_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_fifth, w150D4Samples0029Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0030Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3046, 4060, 6390, 8104], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1910, 2790, 4142, 5558], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![3690, 4446, 6720, 6744], 6⟩, ⟨⟨7846146, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![7208, 8596, 13468, 13928], 12⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692304, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3788, 4072, 6712, 7028], 6⟩, ⟨⟨12692302, 0⟩, ⟨16000000, 0⟩, ⟨12692302, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk01_first : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk01_second : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk01_third : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk01_fourth : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk01_fifth : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0030Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5060, 7216, 11224, 12500], 10⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692304, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4090, 5426, 8946, 10338], 8⟩, ⟨⟨12692302, 0⟩, ⟨16000000, 0⟩, ⟨12692302, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk02_first : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk02_second : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk02_third : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk02_fourth : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030Chunk02_fifth : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0030 : List (SampleRow 4) :=
  w150D4Samples0030Chunk01 ++ w150D4Samples0030Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030_first {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_first, w150D4Samples0030Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030_second {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_second, w150D4Samples0030Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030_third {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_third, w150D4Samples0030Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_fourth, w150D4Samples0030Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0030_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_fifth, w150D4Samples0030Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0031Chunk01 : List (SampleRow 4) := [
  ⟨⟨![1826, 2706, 4466, 5402], 4⟩, ⟨⟨3153840, 0⟩, ⟨0, 0⟩, ⟨3153844, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![5512, 7276, 11509, 11703], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3886, 5806, 9270, 9838], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1892, 2772, 4834, 4902], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2580, 3510, 3570, 4740], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨16000006, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk01_first : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk01_second : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk01_third : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk01_fourth : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk01_fifth : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0031Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5832, 8454, 8766, 12948], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨20000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4914, 7494, 7770, 12222], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨16000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3030, 4908, 5160, 8502], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨16000006, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk02_first : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk02_second : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk02_third : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk02_fourth : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031Chunk02_fifth : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0031 : List (SampleRow 4) :=
  w150D4Samples0031Chunk01 ++ w150D4Samples0031Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031_first {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_first, w150D4Samples0031Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031_second {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_second, w150D4Samples0031Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031_third {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_third, w150D4Samples0031Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_fourth, w150D4Samples0031Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0031_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_fifth, w150D4Samples0031Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0032Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3768, 5376, 5448, 7008], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3840, 5244, 5436, 7080], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3156, 5376, 5448, 7620], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![6780, 10164, 10872, 15384], 12⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨12000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4020, 6660, 7248, 10872], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk01_first : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk01_second : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk01_third : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk01_fourth : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk01_fifth : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0032Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2904, 4884, 5436, 8376], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2550, 3510, 3966, 4374], 4⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3768, 5208, 5892, 6732], 6⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999996, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk02_first : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk02_second : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk02_third : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk02_fourth : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032Chunk02_fifth : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0032 : List (SampleRow 4) :=
  w150D4Samples0032Chunk01 ++ w150D4Samples0032Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032_first {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_first, w150D4Samples0032Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032_second {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_second, w150D4Samples0032Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032_third {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_third, w150D4Samples0032Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_fourth, w150D4Samples0032Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0032_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_fifth, w150D4Samples0032Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0033Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4710, 7032, 7662, 9396], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2520, 3432, 3708, 4740], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4956, 6714, 7866, 9264], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3840, 4902, 5778, 7080], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![5214, 8604, 9690, 12492], 10⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12000006, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk01_first : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk01_second : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk01_third : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk01_fourth : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk01_fifth : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0033Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5454, 8244, 9480, 12822], 10⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨12000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2316, 3228, 4014, 4842], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk02_first : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk02_second : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk02_third : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk02_fourth : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033Chunk02_fifth : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0033 : List (SampleRow 4) :=
  w150D4Samples0033Chunk01 ++ w150D4Samples0033Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033_first {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_first, w150D4Samples0033Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033_second {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_second, w150D4Samples0033Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033_third {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_third, w150D4Samples0033Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_fourth, w150D4Samples0033Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0033_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_fifth, w150D4Samples0033Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0034Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3738, 4800, 5778, 7284], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2910, 4890, 5646, 8154], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1902, 3222, 3726, 5550], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4920, 6768, 8409, 8703], 8⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5844, 8352, 10584, 11220], 10⟩, ⟨⟨13307686, 0⟩, ⟨16000000, 0⟩, ⟨13307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk01_first : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk01_second : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk01_third : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk01_fourth : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk01_fifth : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0034Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2970, 5256, 6318, 7056], 6⟩, ⟨⟨2307688, 0⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨8000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5676, 8184, 10560, 11580], 10⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846148, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk02_first : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk02_second : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk02_third : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk02_fourth : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034Chunk02_fifth : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0034 : List (SampleRow 4) :=
  w150D4Samples0034Chunk01 ++ w150D4Samples0034Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034_first {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_first, w150D4Samples0034Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034_second {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_second, w150D4Samples0034Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034_third {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_third, w150D4Samples0034Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_fourth, w150D4Samples0034Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0034_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_fifth, w150D4Samples0034Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0035Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3882, 6714, 8346, 9858], 8⟩, ⟨⟨2307688, 0⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨12000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3126, 4800, 6390, 7284], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846148, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3546, 5946, 7842, 7866], 7⟩, ⟨⟨12461530, 0⟩, ⟨16000000, 0⟩, ⟨12461534, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3936, 6576, 8976, 9312], 8⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999994, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2808, 4788, 6732, 7272], 6⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999994, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk01_first : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk01_second : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk01_third : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk01_fourth : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk01_fifth : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0035Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2868, 4848, 6849, 7035], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1854, 3174, 4542, 4830], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2628, 3630, 3642, 4500], 4⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4392, 6330, 6354, 8124], 7⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk02_first : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk02_second : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk02_third : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk02_fourth : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035Chunk02_fifth : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0035 : List (SampleRow 4) :=
  w150D4Samples0035Chunk01 ++ w150D4Samples0035Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035_first {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_first, w150D4Samples0035Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035_second {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_second, w150D4Samples0035Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035_third {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_third, w150D4Samples0035Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_fourth, w150D4Samples0035Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0035_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_fifth, w150D4Samples0035Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0036Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3132, 5424, 5448, 7596], 6⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3768, 5436, 5892, 6504], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3630, 5448, 5778, 6744], 6⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3666, 5424, 5790, 6720], 6⟩, ⟨⟨0, 846156⟩, ⟨0, 0⟩, ⟨0, 846156⟩, ⟨6, 0⟩, ⟨846154, 0⟩⟩⟩,
  ⟨⟨![4536, 7248, 7704, 9312], 8⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk01_first : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk01_second : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk01_third : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk01_fourth : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk01_fifth : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0036Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3948, 7248, 7704, 9900], 8⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4032, 6336, 7308, 7524], 7⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3030, 5448, 6378, 6744], 6⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk02_first : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk02_second : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk02_third : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk02_fourth : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036Chunk02_fifth : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0036 : List (SampleRow 4) :=
  w150D4Samples0036Chunk01 ++ w150D4Samples0036Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036_first {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_first, w150D4Samples0036Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036_second {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_second, w150D4Samples0036Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036_third {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_third, w150D4Samples0036Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_fourth, w150D4Samples0036Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0036_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_fifth, w150D4Samples0036Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0037Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3066, 5424, 6390, 6720], 6⟩, ⟨⟨0, 846156⟩, ⟨0, 0⟩, ⟨0, 846156⟩, ⟨6, 0⟩, ⟨846154, 0⟩⟩⟩,
  ⟨⟨![3888, 7248, 8352, 9312], 8⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2784, 5436, 6132, 7248], 6⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1836, 3612, 4470, 4482], 4⟩, ⟨⟨0, 1692312⟩, ⟨0, 0⟩, ⟨0, 1692310⟩, ⟨6, 0⟩, ⟨1692308, 0⟩⟩⟩,
  ⟨⟨![2538, 3869, 3971, 4022], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk01_first : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk01_second : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk01_third : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk01_fourth : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk01_fifth : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0037Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2232, 3852, 3954, 4362], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2436, 3750, 3954, 4260], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2538, 3801, 3903, 4158], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3780, 6672, 6888, 7860], 7⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4068, 7560, 7860, 9312], 8⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk02_first : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk02_second : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk02_third : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk02_fourth : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037Chunk02_fifth : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0037 : List (SampleRow 4) :=
  w150D4Samples0037Chunk01 ++ w150D4Samples0037Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037_first {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_first, w150D4Samples0037Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037_second {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_second, w150D4Samples0037Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037_third {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_third, w150D4Samples0037Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_fourth, w150D4Samples0037Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0037_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_fifth, w150D4Samples0037Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0038Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2874, 5550, 5838, 7338], 6⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1926, 3954, 4209, 4311], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2028, 3852, 4158, 4362], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2232, 3750, 4158, 4260], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2928, 5664, 6276, 6732], 6⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk01_first : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk01_second : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk01_third : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk01_fourth : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk01_fifth : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0038Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2844, 5580, 6192, 6984], 6⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1842, 3666, 4074, 4818], 4⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1926, 4090, 4141, 4243], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 2664, 2676, 6408], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨121076914, 0⟩, ⟨0, 136000012⟩, ⟨2657698, 0⟩⟩⟩,
  ⟨⟨![3984, 4008, 4044, 9564], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨121076914, 0⟩, ⟨0, 136000006⟩, ⟨2002560, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk02_first : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk02_second : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk02_third : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk02_fourth : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk02_fifth : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0038Chunk03 : List (SampleRow 4) := [
  ⟨⟨![3984, 4008, 4446, 9162], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666662, 0⟩, ⟨11037182, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk03_first : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk03_second : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk03_third : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk03_fourth : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038Chunk03_fifth : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0038 : List (SampleRow 4) :=
  w150D4Samples0038Chunk01 ++ w150D4Samples0038Chunk02 ++ w150D4Samples0038Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038_first {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_first, w150D4Samples0038Chunk02_first, w150D4Samples0038Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038_second {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_second, w150D4Samples0038Chunk02_second, w150D4Samples0038Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038_third {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_third, w150D4Samples0038Chunk02_third, w150D4Samples0038Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_fourth, w150D4Samples0038Chunk02_fourth, w150D4Samples0038Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0038_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_fifth, w150D4Samples0038Chunk02_fifth, w150D4Samples0038Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0039Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3984, 4008, 4116, 9492], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 4⟩, ⟨2002566, 0⟩⟩⟩,
  ⟨⟨![2670, 2682, 3588, 5460], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨7999990, 0⟩, ⟨8550002, 0⟩⟩⟩,
  ⟨⟨![4650, 4674, 5946, 9930], 7⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨7999990, 0⟩, ⟨8550002, 0⟩⟩⟩,
  ⟨⟨![2679, 2685, 3642, 5394], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2652, 2676, 3624, 5448], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 10⟩, ⟨7962182, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk01_first : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk01_second : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk01_third : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk01_fourth : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk01_fifth : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0039Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2658, 2670, 3612, 5460], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 10⟩, ⟨15924362, 0⟩⟩⟩,
  ⟨⟨![3999, 4017, 5454, 8130], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2646, 2658, 3612, 5484], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 10⟩, ⟨15924362, 0⟩⟩⟩,
  ⟨⟨![5319, 5349, 7626, 10506], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![3975, 4005, 5496, 8124], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk02_first : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk02_second : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk02_third : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk02_fourth : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039Chunk02_fifth : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0039 : List (SampleRow 4) :=
  w150D4Samples0039Chunk01 ++ w150D4Samples0039Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039_first {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_first, w150D4Samples0039Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039_second {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_second, w150D4Samples0039Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039_third {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_third, w150D4Samples0039Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_fourth, w150D4Samples0039Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0039_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_fifth, w150D4Samples0039Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0040Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3984, 4008, 6552, 7056], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![3984, 4008, 6246, 7362], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![3984, 4008, 6732, 6876], 6⟩, ⟨⟨12692304, 0⟩, ⟨16000000, 0⟩, ⟨12692298, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2652, 2676, 4530, 4542], 4⟩, ⟨⟨17538458, 0⟩, ⟨16000000, 0⟩, ⟨17538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2652, 2664, 4524, 4560], 4⟩, ⟨⟨17538458, 0⟩, ⟨16000000, 0⟩, ⟨17538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk01_first : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk01_second : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk01_third : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk01_fourth : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk01_fifth : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0040Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3996, 4040, 4048, 9516], 6⟩, ⟨⟨0, 8⟩, ⟨124000000, 0⟩, ⟨121076914, 0⟩, ⟨0, 121333334⟩, ⟨7034606, 0⟩⟩⟩,
  ⟨⟨![5328, 5392, 5896, 12184], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666668, 0⟩, ⟨16505338, 0⟩⟩⟩,
  ⟨⟨![5328, 5392, 5456, 12624], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨7564954, 0⟩⟩⟩,
  ⟨⟨![3996, 4048, 5392, 8164], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨7999996, 0⟩, ⟨3525636, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk02_first : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk02_second : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk02_third : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk02_fourth : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040Chunk02_fifth : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0040 : List (SampleRow 4) :=
  w150D4Samples0040Chunk01 ++ w150D4Samples0040Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040_first {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_first, w150D4Samples0040Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040_second {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_second, w150D4Samples0040Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040_third {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_third, w150D4Samples0040Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_fourth, w150D4Samples0040Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0040_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_fifth, w150D4Samples0040Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0041Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4008, 4044, 5364, 8184], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨7999996, 0⟩, ⟨8877560, 0⟩⟩⟩,
  ⟨⟨![5328, 5392, 6712, 11368], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨7999996, 0⟩, ⟨8877560, 0⟩⟩⟩,
  ⟨⟨![4016, 4044, 5456, 8084], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3984, 4044, 5424, 8148], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 4⟩, ⟨7212816, 0⟩⟩⟩,
  ⟨⟨![5336, 5392, 7256, 10816], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk01_first : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk01_second : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk01_third : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk01_fourth : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk01_fifth : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0041Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6656, 6740, 9536, 13068], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3968, 4044, 5480, 8108], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk02_first : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk02_second : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk02_third : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk02_fourth : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041Chunk02_fifth : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0041 : List (SampleRow 4) :=
  w150D4Samples0041Chunk01 ++ w150D4Samples0041Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041_first {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_first, w150D4Samples0041Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041_second {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_second, w150D4Samples0041Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041_third {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_third, w150D4Samples0041Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_fourth, w150D4Samples0041Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0041_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_fifth, w150D4Samples0041Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0042Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5328, 5392, 8704, 9376], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5328, 5392, 8296, 9784], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2684, 2700, 4506, 4510], 4⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999994, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3992, 4048, 6760, 6800], 6⟩, ⟨⟨14269226, 0⟩, ⟨16000000, 0⟩, ⟨14269224, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5328, 5392, 8968, 9112], 8⟩, ⟨⟨14269226, 0⟩, ⟨16000000, 0⟩, ⟨14269222, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk01_first : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk01_second : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk01_third : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk01_fourth : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk01_fifth : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0042Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3980, 4044, 6778, 6798], 6⟩, ⟨⟨17538458, 0⟩, ⟨16000000, 0⟩, ⟨17538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2676, 3126, 3138, 5460], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333336, 0⟩, ⟨9941668, 0⟩⟩⟩,
  ⟨⟨![6000, 6406, 6658, 13336], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333336, 0⟩, ⟨9941668, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk02_first : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk02_second : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk02_third : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk02_fourth : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042Chunk02_fifth : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0042 : List (SampleRow 4) :=
  w150D4Samples0042Chunk01 ++ w150D4Samples0042Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042_first {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_first, w150D4Samples0042Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042_second {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_second, w150D4Samples0042Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042_third {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_third, w150D4Samples0042Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_fourth, w150D4Samples0042Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0042_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_fifth, w150D4Samples0042Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0043Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3996, 4066, 4086, 9452], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 130666664⟩, ⟨1347438, 0⟩⟩⟩,
  ⟨⟨![3996, 4512, 5196, 7896], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨14666666, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![6660, 7216, 8560, 13564], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666666, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![4008, 4374, 5034, 8184], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666666, 0⟩, ⟨8877564, 0⟩⟩⟩,
  ⟨⟨![3996, 4264, 4924, 8416], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666666, 0⟩, ⟨8877564, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk01_first : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk01_second : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk01_third : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk01_fourth : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk01_fifth : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0043Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3984, 4404, 5424, 7788], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6666666, 0⟩, ⟨6174360, 0⟩⟩⟩,
  ⟨⟨![5342, 5742, 7262, 10454], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 4074, 5424, 8118], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666666, 0⟩, ⟨6174360, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk02_first : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk02_second : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk02_third : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk02_fourth : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043Chunk02_fifth : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0043 : List (SampleRow 4) :=
  w150D4Samples0043Chunk01 ++ w150D4Samples0043Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043_first {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_first, w150D4Samples0043Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043_second {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_second, w150D4Samples0043Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043_third {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_third, w150D4Samples0043Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_fourth, w150D4Samples0043Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0043_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_fifth, w150D4Samples0043Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
