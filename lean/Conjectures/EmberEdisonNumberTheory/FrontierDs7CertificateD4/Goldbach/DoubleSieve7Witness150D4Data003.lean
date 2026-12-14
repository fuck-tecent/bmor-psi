import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D4Data003 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0044Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3998, 4060, 5438, 8104], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4584, 5952, 7068], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![7982, 8642, 11426, 15150], 12⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2642, 2706, 3650, 5402], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4548, 6444, 6612], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk01_first : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk01_second : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk01_third : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk01_fourth : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk01_fifth : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0044Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5328, 5928, 8568, 8976], 8⟩, ⟨⟨10269226, 0⟩, ⟨16000000, 0⟩, ⟨10269228, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 4422, 6402, 6792], 6⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538458, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk02_first : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk02_second : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk02_third : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk02_fourth : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044Chunk02_fifth : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0044 : List (SampleRow 4) :=
  w150D4Samples0044Chunk01 ++ w150D4Samples0044Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044_first {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_first, w150D4Samples0044Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044_second {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_second, w150D4Samples0044Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044_third {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_third, w150D4Samples0044Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_fourth, w150D4Samples0044Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0044_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_fifth, w150D4Samples0044Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0045Chunk01 : List (SampleRow 4) := [
  ⟨⟨![6660, 7084, 10636, 11620], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4144, 6172, 7288], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5336, 5496, 8970, 8998], 8⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999996, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5312, 5452, 8980, 9056], 8⟩, ⟨⟨14269226, 0⟩, ⟨16000000, 0⟩, ⟨14269226, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4072, 6712, 6820], 6⟩, ⟨⟨14269226, 0⟩, ⟨16000000, 0⟩, ⟨14269224, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk01_first : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk01_second : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk01_third : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk01_fourth : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk01_fifth : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0045Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2648, 2712, 4516, 4524], 4⟩, ⟨⟨17538458, 0⟩, ⟨16000000, 0⟩, ⟨17538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 5202, 5334, 7068], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨15999994, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk02_first : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk02_second : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk02_third : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk02_fourth : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045Chunk02_fifth : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0045 : List (SampleRow 4) :=
  w150D4Samples0045Chunk01 ++ w150D4Samples0045Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045_first {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_first, w150D4Samples0045Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045_second {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_second, w150D4Samples0045Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045_third {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_third, w150D4Samples0045Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_fourth, w150D4Samples0045Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0045_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_fifth, w150D4Samples0045Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0046Chunk01 : List (SampleRow 4) := [
  ⟨⟨![6660, 8130, 8514, 12696], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨19999994, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4728, 4752, 8124], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨15999994, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2676, 3588, 3636, 4500], 4⟩, ⟨⟨12576918, 0⟩, ⟨16000000, 0⟩, ⟨12576918, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 3588, 3624, 4536], 4⟩, ⟨⟨3999996, 0⟩, ⟨0, 0⟩, ⟨3999994, 0⟩, ⟨7999994, 0⟩, ⟨3687180, 0⟩⟩⟩,
  ⟨⟨![3984, 5184, 5424, 7008], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨7999994, 0⟩, ⟨3687180, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk01_first : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk01_second : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk01_third : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk01_fourth : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk01_fifth : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0046Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2664, 3576, 3636, 4524], 4⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538456, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4008, 5148, 5448, 6996], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 4854, 5424, 7338], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨11999994, 0⟩, ⟨3687180, 0⟩⟩⟩,
  ⟨⟨![4008, 4830, 5448, 7314], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk02_first : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk02_second : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk02_third : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk02_fourth : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046Chunk02_fifth : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0046 : List (SampleRow 4) :=
  w150D4Samples0046Chunk01 ++ w150D4Samples0046Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046_first {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_first, w150D4Samples0046Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046_second {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_second, w150D4Samples0046Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046_third {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_third, w150D4Samples0046Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_fourth, w150D4Samples0046Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0046_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_fifth, w150D4Samples0046Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0047Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3996, 5208, 5892, 6504], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846150, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5328, 6780, 7716, 8976], 8⟩, ⟨⟨12576918, 0⟩, ⟨16000000, 0⟩, ⟨12576918, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 5046, 5778, 6792], 6⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538456, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5328, 6564, 7572, 9336], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4788, 5544, 7272], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk01_first : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk01_second : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk01_third : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk01_fourth : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk01_fifth : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0047Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5988, 7452, 9288, 9672], 9⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4656, 5550, 7146, 7848], 7⟩, ⟨⟨14884610, 0⟩, ⟨16000000, 0⟩, ⟨14884610, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 3156, 4068, 4524], 4⟩, ⟨⟨15846150, 0⟩, ⟨16000000, 0⟩, ⟨15846148, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk02_first : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk02_second : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk02_third : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk02_fourth : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047Chunk02_fifth : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0047 : List (SampleRow 4) :=
  w150D4Samples0047Chunk01 ++ w150D4Samples0047Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047_first {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_first, w150D4Samples0047Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047_second {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_second, w150D4Samples0047Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047_third {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_third, w150D4Samples0047Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_fourth, w150D4Samples0047Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0047_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_fifth, w150D4Samples0047Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0048Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2676, 3630, 3642, 4452], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 3618, 3630, 4500], 4⟩, ⟨⟨2423076, 0⟩, ⟨0, 0⟩, ⟨2423072, 0⟩, ⟨0, 6⟩, ⟨7374360, 0⟩⟩⟩,
  ⟨⟨![2664, 3612, 3636, 4488], 4⟩, ⟨⟨730768, 0⟩, ⟨0, 0⟩, ⟨730766, 0⟩, ⟨0, 6⟩, ⟨4533334, 0⟩⟩⟩,
  ⟨⟨![2676, 3618, 3630, 4476], 4⟩, ⟨⟨0, 961540⟩, ⟨0, 0⟩, ⟨0, 961540⟩, ⟨0, 6⟩, ⟨1692308, 0⟩⟩⟩,
  ⟨⟨![2652, 3606, 3618, 4524], 4⟩, ⟨⟨6307692, 0⟩, ⟨0, 0⟩, ⟨6307688, 0⟩, ⟨0, 6⟩, ⟨7374360, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk01_first : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk01_second : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk01_third : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk01_fourth : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk01_fifth : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0048Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2676, 3636, 4038, 4050], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 5424, 5790, 6402], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨3687180, 0⟩⟩⟩,
  ⟨⟨![4008, 5448, 5766, 6378], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 3612, 3660, 4476], 4⟩, ⟨⟨730768, 0⟩, ⟨0, 0⟩, ⟨730766, 0⟩, ⟨0, 6⟩, ⟨4533334, 0⟩⟩⟩,
  ⟨⟨![2652, 3612, 4062, 4074], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨3687180, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk02_first : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk02_second : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk02_third : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk02_fourth : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk02_fifth : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0048Chunk03 : List (SampleRow 4) := [
  ⟨⟨![4668, 6612, 6900, 7020], 7⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 5568, 5760, 6276], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk03_first : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk03_second : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk03_third : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk03_fourth : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048Chunk03_fifth : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0048 : List (SampleRow 4) :=
  w150D4Samples0048Chunk01 ++ w150D4Samples0048Chunk02 ++ w150D4Samples0048Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048_first {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_first, w150D4Samples0048Chunk02_first, w150D4Samples0048Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048_second {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_second, w150D4Samples0048Chunk02_second, w150D4Samples0048Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048_third {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_third, w150D4Samples0048Chunk02_third, w150D4Samples0048Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_fourth, w150D4Samples0048Chunk02_fourth, w150D4Samples0048Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0048_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_fifth, w150D4Samples0048Chunk02_fifth, w150D4Samples0048Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0049Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2692, 2696, 2700, 6312], 4⟩, ⟨⟨130461530, 0⟩, ⟨124000000, 0⟩, ⟨121076914, 0⟩, ⟨0, 91999996⟩, ⟨17753832, 0⟩⟩⟩,
  ⟨⟨![4040, 4048, 4398, 9114], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨17333340, 0⟩, ⟨27660676, 0⟩⟩⟩,
  ⟨⟨![3364, 3372, 3392, 7872], 5⟩, ⟨⟨130461530, 0⟩, ⟨124000000, 0⟩, ⟨121076918, 0⟩, ⟨0, 118666660⟩, ⟨18814522, 0⟩⟩⟩,
  ⟨⟨![2701, 2703, 3598, 5398], 4⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538452, 0⟩, ⟨22666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![2692, 2700, 3592, 5416], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨22666668, 0⟩, ⟨10289734, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk01_first : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk01_second : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk01_third : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk01_fourth : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk01_fifth : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0049Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4040, 4048, 5344, 8168], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨22666668, 0⟩, ⟨14892300, 0⟩⟩⟩,
  ⟨⟨![4045, 4051, 5394, 8110], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨22666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![4040, 4048, 5010, 8502], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨22666668, 0⟩, ⟨14892300, 0⟩⟩⟩,
  ⟨⟨![5389, 5399, 7244, 10768], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![4037, 4047, 5408, 8108], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk02_first : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk02_second : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk02_third : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk02_fourth : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049Chunk02_fifth : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0049 : List (SampleRow 4) :=
  w150D4Samples0049Chunk01 ++ w150D4Samples0049Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049_first {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_first, w150D4Samples0049Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049_second {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_second, w150D4Samples0049Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049_third {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_third, w150D4Samples0049Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_fourth, w150D4Samples0049Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0049_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_fifth, w150D4Samples0049Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0050Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4040, 4048, 5778, 7734], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![4040, 4048, 6504, 7008], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![4040, 4048, 6198, 7314], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![2692, 2700, 4502, 4506], 4⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨14666668, 0⟩, ⟨5687172, 0⟩⟩⟩,
  ⟨⟨![2696, 2700, 4496, 4508], 4⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨14666668, 0⟩, ⟨5687172, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk01_first : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk01_second : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk01_third : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk01_fourth : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk01_fifth : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0050Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4040, 4048, 6720, 6792], 6⟩, ⟨⟨15846148, 0⟩, ⟨16000000, 0⟩, ⟨15846146, 0⟩, ⟨14666668, 0⟩, ⟨5687172, 0⟩⟩⟩,
  ⟨⟨![4044, 4674, 4702, 8180], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333342, 0⟩, ⟨21627348, 0⟩⟩⟩,
  ⟨⟨![6064, 6484, 6736, 13116], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333342, 0⟩, ⟨21627348, 0⟩⟩⟩,
  ⟨⟨![2692, 2706, 2710, 6292], 4⟩, ⟨⟨130461530, 0⟩, ⟨124000000, 0⟩, ⟨121076920, 0⟩, ⟨0, 130666658⟩, ⟨13127348, 0⟩⟩⟩,
  ⟨⟨![4044, 4500, 5172, 7884], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨14666672, 0⟩, ⟨9781620, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk02_first : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk02_second : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk02_third : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk02_fourth : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050Chunk02_fifth : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0050 : List (SampleRow 4) :=
  w150D4Samples0050Chunk01 ++ w150D4Samples0050Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050_first {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_first, w150D4Samples0050Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050_second {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_second, w150D4Samples0050Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050_third {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_third, w150D4Samples0050Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_fourth, w150D4Samples0050Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0050_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_fifth, w150D4Samples0050Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0051Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5398, 5742, 7190, 10470], 8⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000006, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![6064, 6528, 7640, 12168], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666672, 0⟩, ⟨9781620, 0⟩⟩⟩,
  ⟨⟨![5392, 5820, 6700, 10888], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666672, 0⟩, ⟨15422646, 0⟩⟩⟩,
  ⟨⟨![4046, 4060, 5390, 8104], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨8000006, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![4044, 4248, 4908, 8400], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666672, 0⟩, ⟨15422646, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk01_first : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk01_second : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk01_third : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk01_fourth : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk01_fifth : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0051Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6738, 7202, 9050, 13010], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![2690, 2706, 3602, 5402], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![2700, 3140, 4052, 4508], 4⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk02_first : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk02_second : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk02_third : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk02_fourth : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051Chunk02_fifth : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0051 : List (SampleRow 4) :=
  w150D4Samples0051Chunk01 ++ w150D4Samples0051Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051_first {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_first, w150D4Samples0051Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051_second {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_second, w150D4Samples0051Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051_third {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_third, w150D4Samples0051Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_fourth, w150D4Samples0051Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0051_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_fifth, w150D4Samples0051Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0052Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4720, 5350, 6946, 8184], 7⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![6740, 7272, 9584, 12404], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![4044, 4532, 6420, 6604], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![5392, 5900, 8540, 8968], 8⟩, ⟨⟨11846148, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨6217518, 0⟩⟩⟩,
  ⟨⟨![4048, 4402, 6390, 6760], 6⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk01_first : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk01_second : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk01_third : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk01_fourth : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk01_fifth : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0052Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6740, 7060, 10620, 11580], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![4044, 4128, 6156, 7272], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk02_first : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk02_second : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk02_third : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk02_fourth : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052Chunk02_fifth : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0052 : List (SampleRow 4) :=
  w150D4Samples0052Chunk01 ++ w150D4Samples0052Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052_first {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_first, w150D4Samples0052Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052_second {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_second, w150D4Samples0052Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052_third {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_third, w150D4Samples0052Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_fourth, w150D4Samples0052Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0052_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_fifth, w150D4Samples0052Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0053Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4716, 4784, 7838, 7862], 7⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨6217520, 0⟩⟩⟩,
  ⟨⟨![4048, 4076, 6716, 6760], 6⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨6217518, 0⟩⟩⟩,
  ⟨⟨![4044, 4068, 6708, 6780], 6⟩, ⟨⟨15846148, 0⟩, ⟨16000000, 0⟩, ⟨15846148, 0⟩, ⟨6, 0⟩, ⟨6217518, 0⟩⟩⟩,
  ⟨⟨![2700, 3594, 3598, 4508], 4⟩, ⟨⟨22615374, 0⟩, ⟨32000000, 0⟩, ⟨22615380, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4044, 5178, 5318, 7060], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨16000000, 0⟩, ⟨2153842, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk01_first : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk01_second : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk01_third : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk01_fourth : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk01_fifth : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0053Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4048, 5172, 5392, 6988], 6⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538452, 0⟩, ⟨8000000, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![2700, 3590, 3594, 4516], 4⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![6740, 8102, 8474, 12684], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨20000000, 0⟩, ⟨2153842, 0⟩⟩⟩,
  ⟨⟨![4048, 4838, 5392, 7322], 6⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538452, 0⟩, ⟨8000000, 0⟩, ⟨1076918, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk02_first : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk02_second : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk02_third : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk02_fourth : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053Chunk02_fifth : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0053 : List (SampleRow 4) :=
  w150D4Samples0053Chunk01 ++ w150D4Samples0053Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053_first {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_first, w150D4Samples0053Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053_second {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_second, w150D4Samples0053Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053_third {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_third, w150D4Samples0053Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_fourth, w150D4Samples0053Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0053_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_fifth, w150D4Samples0053Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0054Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4044, 4720, 4728, 8108], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨16000000, 0⟩, ⟨2153842, 0⟩⟩⟩,
  ⟨⟨![2700, 3596, 3644, 4460], 4⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4044, 5368, 5452, 6736], 6⟩, ⟨⟨14153840, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨0, 0⟩, ⟨1076920, 0⟩⟩⟩,
  ⟨⟨![4048, 5352, 5440, 6760], 6⟩, ⟨⟨10153840, 0⟩, ⟨16000000, 0⟩, ⟨10153842, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![4048, 5392, 5436, 6724], 6⟩, ⟨⟨12461532, 0⟩, ⟨16000000, 0⟩, ⟨12461536, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk01_first : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk01_second : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk01_third : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk01_fourth : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk01_fifth : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0054Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2700, 3592, 3604, 4504], 4⟩, ⟨⟨8461532, 0⟩, ⟨16000000, 0⟩, ⟨8461536, 0⟩, ⟨0, 0⟩, ⟨846148, 0⟩⟩⟩,
  ⟨⟨![5392, 6848, 7248, 9312], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![5392, 6424, 7248, 9736], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![2700, 3596, 4050, 4054], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk02_first : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk02_second : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk02_third : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk02_fourth : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054Chunk02_fifth : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0054 : List (SampleRow 4) :=
  w150D4Samples0054Chunk01 ++ w150D4Samples0054Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054_first {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_first, w150D4Samples0054Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054_second {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_second, w150D4Samples0054Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054_third {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_third, w150D4Samples0054Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_fourth, w150D4Samples0054Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0054_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_fifth, w150D4Samples0054Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0055Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4044, 5184, 5880, 6492], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846150, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![4048, 5392, 5774, 6386], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5392, 6736, 7704, 8968], 8⟩, ⟨⟨14153840, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨0, 0⟩, ⟨1076920, 0⟩⟩⟩,
  ⟨⟨![4048, 5018, 5774, 6760], 6⟩, ⟨⟨10153840, 0⟩, ⟨16000000, 0⟩, ⟨10153842, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![5392, 6544, 7552, 9312], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk01_first : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk01_second : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk01_third : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk01_fourth : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk01_fifth : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0055Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4044, 4772, 5528, 7256], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![5392, 6532, 8244, 8632], 8⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![4044, 4736, 6104, 6716], 6⟩, ⟨⟨16461532, 0⟩, ⟨16000000, 0⟩, ⟨16461534, 0⟩, ⟨0, 0⟩, ⟨1076920, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk02_first : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk02_second : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk02_third : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk02_fourth : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055Chunk02_fifth : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0055 : List (SampleRow 4) :=
  w150D4Samples0055Chunk01 ++ w150D4Samples0055Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055_first {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_first, w150D4Samples0055Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055_second {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_second, w150D4Samples0055Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055_third {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_third, w150D4Samples0055Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_fourth, w150D4Samples0055Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0055_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_fifth, w150D4Samples0055Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0056Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4720, 6334, 6366, 7780], 7⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4044, 5410, 5430, 6716], 6⟩, ⟨⟨615382, 0⟩, ⟨0, 0⟩, ⟨615384, 0⟩, ⟨0, 0⟩, ⟨1692304, 0⟩⟩⟩,
  ⟨⟨![4720, 6348, 7050, 7082], 7⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5392, 7248, 7672, 8488], 8⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![6744, 9460, 9826, 9970], 10⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk01_first : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk01_second : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk01_third : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk01_fourth : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk01_fifth : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0056Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4044, 5560, 5736, 6260], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2946, 3054, 3108, 5292], 4⟩, ⟨⟨0, 9538470⟩, ⟨0, 16000000⟩, ⟨0, 9538466⟩, ⟨16000010, 0⟩, ⟨9538464, 0⟩⟩⟩,
  ⟨⟨![5655, 6069, 6202, 10874], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨8000010, 0⟩, ⟨9538464, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk02_first : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk02_second : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk02_third : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk02_fourth : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056Chunk02_fifth : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0056 : List (SampleRow 4) :=
  w150D4Samples0056Chunk01 ++ w150D4Samples0056Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056_first {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_first, w150D4Samples0056Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056_second {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_second, w150D4Samples0056Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056_third {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_third, w150D4Samples0056Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_fourth, w150D4Samples0056Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0056_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_fifth, w150D4Samples0056Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0057Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4171, 4367, 4556, 8506], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨8000010, 0⟩, ⟨9538464, 0⟩⟩⟩,
  ⟨⟨![3036, 3108, 3528, 4728], 4⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000010, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![4170, 4500, 5046, 7884], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨14666676, 0⟩, ⟨5294872, 0⟩⟩⟩,
  ⟨⟨![2874, 2982, 3252, 5292], 4⟩, ⟨⟨0, 9538470⟩, ⟨0, 16000000⟩, ⟨0, 9538466⟩, ⟨21333342, 0⟩, ⟨9897436, 0⟩⟩⟩,
  ⟨⟨![7094, 7388, 8798, 12720], 10⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000010, 0⟩, ⟨692308, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk01_first : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk01_second : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk01_third : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk01_fourth : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk01_fifth : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0057Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4060, 4390, 5046, 8104], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10666676, 0⟩, ⟨5294872, 0⟩⟩⟩,
  ⟨⟨![5515, 5827, 6600, 10858], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨13333342, 0⟩, ⟨9897436, 0⟩⟩⟩,
  ⟨⟨![2706, 2708, 3584, 5402], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨8000010, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![2751, 2845, 3238, 5566], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨13333342, 0⟩, ⟨9897436, 0⟩⟩⟩,
  ⟨⟨![3126, 3138, 3636, 4500], 4⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk02_first : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk02_second : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk02_third : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk02_fourth : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057Chunk02_fifth : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0057 : List (SampleRow 4) :=
  w150D4Samples0057Chunk01 ++ w150D4Samples0057Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057_first {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_first, w150D4Samples0057Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057_second {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_second, w150D4Samples0057Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057_third {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_third, w150D4Samples0057Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_fourth, w150D4Samples0057Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0057_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_fifth, w150D4Samples0057Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0058Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5250, 5418, 6348, 8184], 7⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![5614, 5990, 7248, 9948], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![2991, 3093, 3954, 4362], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![6516, 6956, 8816, 10112], 9⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![7126, 7582, 9652, 11640], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk01_first : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk01_second : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk01_third : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk01_fourth : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk01_fifth : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0058Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5519, 5857, 7628, 9796], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![4182, 4520, 6351, 6547], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk02_first : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk02_second : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk02_third : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk02_fourth : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058Chunk02_fifth : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0058 : List (SampleRow 4) :=
  w150D4Samples0058Chunk01 ++ w150D4Samples0058Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058_first {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_first, w150D4Samples0058Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058_second {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_second, w150D4Samples0058Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058_third {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_third, w150D4Samples0058Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_fourth, w150D4Samples0058Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0058_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_fifth, w150D4Samples0058Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0059Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2889, 2991, 4158, 4362], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![4072, 4418, 6398, 6712], 6⟩, ⟨⟨11846148, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![6214, 6544, 9534, 10108], 9⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![5480, 5624, 8452, 9244], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![2721, 2755, 4090, 4834], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk01_first : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk01_second : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk01_third : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk01_fourth : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk01_fifth : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0059Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2712, 2736, 4472, 4480], 4⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![4066, 4078, 6708, 6748], 6⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![2706, 2710, 4468, 4516], 4⟩, ⟨⟨15846148, 0⟩, ⟨16000000, 0⟩, ⟨15846148, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![3042, 3447, 3549, 4362], 4⟩, ⟨⟨25999992, 0⟩, ⟨32000000, 0⟩, ⟨25999996, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5856, 6870, 7090, 8984], 8⟩, ⟨⟨22615374, 0⟩, ⟨32000000, 0⟩, ⟨22615380, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk02_first : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk02_second : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk02_third : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk02_fourth : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059Chunk02_fifth : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0059 : List (SampleRow 4) :=
  w150D4Samples0059Chunk01 ++ w150D4Samples0059Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059_first {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_first, w150D4Samples0059Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059_second {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_second, w150D4Samples0059Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059_third {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_third, w150D4Samples0059Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_fourth, w150D4Samples0059Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0059_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_fifth, w150D4Samples0059Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0060Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2772, 3414, 3482, 4732], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨16000006, 0⟩, ⟨4230768, 0⟩⟩⟩,
  ⟨⟨![5734, 6630, 7048, 9388], 8⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000006, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![5916, 6740, 6900, 9244], 8⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5588, 6449, 6629, 10134], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨20000006, 0⟩, ⟨4230768, 0⟩⟩⟩,
  ⟨⟨![5734, 6410, 6934, 9722], 8⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000006, 0⟩, ⟨2115384, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk01_first : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk01_second : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk01_third : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk01_fourth : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk01_fifth : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0060Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3102, 3207, 3249, 4842], 4⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨0, 3999994⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2706, 3145, 3147, 5402], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨16000006, 0⟩, ⟨4230768, 0⟩⟩⟩,
  ⟨⟨![3132, 3588, 3636, 4044], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5742, 7172, 7268, 8618], 8⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk02_first : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk02_second : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk02_third : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk02_fourth : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060Chunk02_fifth : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0060 : List (SampleRow 4) :=
  w150D4Samples0060Chunk01 ++ w150D4Samples0060Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060_first {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_first, w150D4Samples0060Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060_second {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_second, w150D4Samples0060Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060_third {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_third, w150D4Samples0060Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_fourth, w150D4Samples0060Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0060_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_fifth, w150D4Samples0060Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0061Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4512, 5160, 5436, 6492], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2712, 3568, 3640, 4480], 4⟩, ⟨⟨14153840, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![5734, 6810, 7264, 8992], 8⟩, ⟨⟨10153840, 0⟩, ⟨16000000, 0⟩, ⟨10153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![4072, 5380, 5436, 6712], 6⟩, ⟨⟨12461532, 0⟩, ⟨16000000, 0⟩, ⟨12461536, 0⟩, ⟨6, 0⟩, ⟨846154, 0⟩⟩⟩,
  ⟨⟨![5754, 6850, 7228, 8968], 8⟩, ⟨⟨8461532, 0⟩, ⟨16000000, 0⟩, ⟨8461536, 0⟩, ⟨6, 0⟩, ⟨846154, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk01_first : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk01_second : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk01_third : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk01_fourth : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk01_fifth : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0061Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5680, 6560, 7248, 9312], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![4120, 4780, 5436, 7264], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![5946, 7070, 7743, 8041], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk02_first : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk02_second : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk02_third : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk02_fourth : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061Chunk02_fifth : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0061 : List (SampleRow 4) :=
  w150D4Samples0061Chunk01 ++ w150D4Samples0061Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061_first {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_first, w150D4Samples0061Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061_second {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_second, w150D4Samples0061Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061_third {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_third, w150D4Samples0061Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_fourth, w150D4Samples0061Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0061_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_fifth, w150D4Samples0061Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0062Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4182, 5046, 5880, 6492], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![2940, 3246, 3852, 4362], 4⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![5734, 7054, 7598, 8414], 8⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3042, 3348, 3750, 4260], 4⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4072, 5038, 5778, 6712], 6⟩, ⟨⟨14153840, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk01_first : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk01_second : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk01_third : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk01_fourth : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk01_fifth : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0062Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5632, 6590, 7598, 8980], 8⟩, ⟨⟨10153840, 0⟩, ⟨16000000, 0⟩, ⟨10153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![4180, 4840, 5596, 6984], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![2730, 3170, 3674, 4826], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![4174, 4834, 6147, 6445], 6⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![2712, 3152, 4064, 4472], 4⟩, ⟨⟨16461532, 0⟩, ⟨16000000, 0⟩, ⟨16461536, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk02_first : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk02_second : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk02_third : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk02_fourth : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062Chunk02_fifth : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0062 : List (SampleRow 4) :=
  w150D4Samples0062Chunk01 ++ w150D4Samples0062Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062_first {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_first, w150D4Samples0062Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062_second {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_second, w150D4Samples0062Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062_third {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_third, w150D4Samples0062Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_fourth, w150D4Samples0062Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0062_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_fifth, w150D4Samples0062Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0063Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3894, 4524, 4548, 5034], 5⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5710, 7228, 7260, 8602], 8⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2712, 3604, 3612, 4472], 4⟩, ⟨⟨615382, 0⟩, ⟨0, 0⟩, ⟨615384, 0⟩, ⟨6, 0⟩, ⟨1692308, 0⟩⟩⟩,
  ⟨⟨![7384, 9060, 9582, 9974], 10⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4240, 5436, 5656, 6268], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk01_first : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk01_second : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk01_third : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk01_fourth : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk01_fifth : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0063Chunk02 : List (SampleRow 4) := [
  ⟨⟨![7176, 9377, 9596, 9851], 10⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2790, 3691, 3777, 4142], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3578, 3590, 3596, 3636], 4⟩, ⟨⟨21384608, 0⟩, ⟨32000000, 0⟩, ⟨21384612, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5169, 5295, 5358, 5778], 6⟩, ⟨⟨21384608, 0⟩, ⟨32000000, 0⟩, ⟨21384612, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk02_first : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk02_second : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk02_third : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk02_fourth : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063Chunk02_fifth : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0063 : List (SampleRow 4) :=
  w150D4Samples0063Chunk01 ++ w150D4Samples0063Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063_first {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_first, w150D4Samples0063Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063_second {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_second, w150D4Samples0063Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063_third {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_third, w150D4Samples0063Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_fourth, w150D4Samples0063Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0063_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_fifth, w150D4Samples0063Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0064Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5683, 5872, 6139, 7506], 7⟩, ⟨⟨28307684, 0⟩, ⟨32000000, 0⟩, ⟨28307688, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5588, 5720, 6044, 7848], 7⟩, ⟨⟨24923066, 0⟩, ⟨32000000, 0⟩, ⟨24923072, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4768, 4846, 5002, 6984], 6⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3158, 3179, 3221, 4842], 4⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨0, 4000000⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3552, 3588, 3624, 3636], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk01_first : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk01_second : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk01_third : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk01_fourth : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk01_fifth : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0064Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3570, 3582, 3612, 3636], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5010, 5376, 5448, 5766], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5922, 6150, 6336, 6792], 7⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5616, 5844, 6336, 7404], 7⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3150, 3162, 3612, 4476], 4⟩, ⟨⟨10769224, 0⟩, ⟨16000000, 0⟩, ⟨10769228, 0⟩, ⟨0, 0⟩, ⟨846154, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk02_first : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk02_second : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk02_third : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk02_fourth : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064Chunk02_fifth : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0064 : List (SampleRow 4) :=
  w150D4Samples0064Chunk01 ++ w150D4Samples0064Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064_first {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_first, w150D4Samples0064Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064_second {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_second, w150D4Samples0064Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064_third {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_third, w150D4Samples0064Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_fourth, w150D4Samples0064Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0064_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_fifth, w150D4Samples0064Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0065Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4908, 5262, 5619, 5811], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3297, 3399, 3750, 3954], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3195, 3297, 3750, 4158], 4⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3528, 3612, 3624, 3636], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4986, 5424, 5448, 5742], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk01_first : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk01_second : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk01_third : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk01_fourth : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk01_fifth : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0065Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4884, 5436, 5556, 5724], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3222, 3674, 3713, 3791], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk02_first : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk02_second : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk02_third : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk02_fourth : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065Chunk02_fifth : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0065 : List (SampleRow 4) :=
  w150D4Samples0065Chunk01 ++ w150D4Samples0065Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065_first {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_first, w150D4Samples0065Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065_second {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_second, w150D4Samples0065Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065_third {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_third, w150D4Samples0065Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_fourth, w150D4Samples0065Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0065_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_fifth, w150D4Samples0065Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
