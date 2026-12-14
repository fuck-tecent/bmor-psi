import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D4Data001 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0001Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3279, 3288, 3297, 8136], 5⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4478, 4553, 4595, 11574], 7⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4212, 4401, 4557, 12030], 7⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4047, 4326, 4527, 12300], 7⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![3344, 3680, 3848, 10728], 6⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk01_first : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk01_second : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk01_third : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk01_fourth : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk01_fifth : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0001Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3256, 3640, 3832, 10872], 6⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨8307682, 0⟩, ⟨2666678, 0⟩, ⟨8923068, 0⟩⟩⟩,
  ⟨⟨![2313, 3201, 3234, 9252], 5⟩, ⟨⟨5230754, 0⟩, ⟨0, 0⟩, ⟨12923066, 0⟩, ⟨12000010, 0⟩, ⟨5717940, 0⟩⟩⟩,
  ⟨⟨![3600, 4113, 4554, 12933], 7⟩, ⟨⟨2615370, 0⟩, ⟨0, 0⟩, ⟨10615374, 0⟩, ⟨7333344, 0⟩, ⟨7320504, 0⟩⟩⟩,
  ⟨⟨![3234, 3576, 3747, 11043], 6⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨8307682, 0⟩, ⟨2666678, 0⟩, ⟨8923068, 0⟩⟩⟩,
  ⟨⟨![3315, 4296, 4419, 13170], 7⟩, ⟨⟨5230754, 0⟩, ⟨0, 0⟩, ⟨12923066, 0⟩, ⟨12000010, 0⟩, ⟨5717940, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk02_first : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk02_second : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk02_third : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk02_fourth : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001Chunk02_fifth : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0001 : List (SampleRow 4) :=
  w150D4Samples0001Chunk01 ++ w150D4Samples0001Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001_first {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_first, w150D4Samples0001Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001_second {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_second, w150D4Samples0001Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001_third {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_third, w150D4Samples0001Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_fourth, w150D4Samples0001Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0001_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_fifth, w150D4Samples0001Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0002Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4659, 5106, 5694, 16941], 9⟩, ⟨⟨2615370, 0⟩, ⟨0, 0⟩, ⟨10615374, 0⟩, ⟨7333344, 0⟩, ⟨7320504, 0⟩⟩⟩,
  ⟨⟨![3294, 3456, 3537, 11313], 6⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨8307682, 0⟩, ⟨2666678, 0⟩, ⟨8923068, 0⟩⟩⟩,
  ⟨⟨![4410, 5070, 5397, 17523], 9⟩, ⟨⟨0, 16⟩, ⟨0, 0⟩, ⟨9999990, 0⟩, ⟨12000010, 0⟩, ⟨5717940, 0⟩⟩⟩,
  ⟨⟨![2127, 2172, 2262, 7839], 4⟩, ⟨⟨2615368, 0⟩, ⟨0, 0⟩, ⟨12307682, 0⟩, ⟨16666676, 0⟩, ⟨4115376, 0⟩⟩⟩,
  ⟨⟨![4569, 4764, 5601, 17466], 9⟩, ⟨⟨0, 2615400⟩, ⟨0, 0⟩, ⟨7692298, 0⟩, ⟨7333344, 0⟩, ⟨7320504, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk01_first : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk01_second : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk01_third : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk01_fourth : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk01_fifth : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0002Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2224, 2248, 2260, 7668], 4⟩, ⟨⟨0, 5230784⟩, ⟨0, 0⟩, ⟨5384606, 0⟩, ⟨2666678, 0⟩, ⟨8923068, 0⟩⟩⟩,
  ⟨⟨![3306, 3771, 4212, 13911], 7⟩, ⟨⟨0, 2615400⟩, ⟨0, 24000000⟩, ⟨7384606, 0⟩, ⟨36000010, 0⟩, ⟨5717940, 0⟩⟩⟩,
  ⟨⟨![3005, 3152, 3446, 11997], 6⟩, ⟨⟨0, 16⟩, ⟨0, 24000000⟩, ⟨9692298, 0⟩, ⟨40666676, 0⟩, ⟨4115376, 0⟩⟩⟩,
  ⟨⟨![2394, 2451, 3243, 9912], 5⟩, ⟨⟨0, 5230784⟩, ⟨0, 24000000⟩, ⟨5076914, 0⟩, ⟨31333344, 0⟩, ⟨7320504, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk02_first : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk02_second : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk02_third : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk02_fourth : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002Chunk02_fifth : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0002 : List (SampleRow 4) :=
  w150D4Samples0002Chunk01 ++ w150D4Samples0002Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002_first {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_first, w150D4Samples0002Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002_second {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_second, w150D4Samples0002Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002_third {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_third, w150D4Samples0002Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_fourth, w150D4Samples0002Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0002_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_fifth, w150D4Samples0002Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0003Chunk01 : List (SampleRow 4) := [
  ⟨⟨![1892, 1994, 2198, 8316], 4⟩, ⟨⟨9076906, 0⟩, ⟨0, 0⟩, ⟨9076912, 0⟩, ⟨26000010, 0⟩, ⟨4088452, 0⟩⟩⟩,
  ⟨⟨![5220, 5250, 5328, 13002], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩,
  ⟨⟨![6324, 6498, 6660, 16518], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩,
  ⟨⟨![5868, 6270, 6660, 17202], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩,
  ⟨⟨![5598, 6180, 6660, 17562], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk01_first : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk01_second : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk01_third : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk01_fourth : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk01_fifth : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0003Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4236, 4932, 5328, 14304], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩,
  ⟨⟨![3036, 3636, 4008, 10920], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333338, 0⟩, ⟨8573928, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk02_first : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk02_second : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk02_third : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk02_fourth : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003Chunk02_fifth : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0003 : List (SampleRow 4) :=
  w150D4Samples0003Chunk01 ++ w150D4Samples0003Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003_first {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_first, w150D4Samples0003Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003_second {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_second, w150D4Samples0003Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003_third {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_third, w150D4Samples0003Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_fourth, w150D4Samples0003Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0003_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_fifth, w150D4Samples0003Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0004Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4110, 4890, 5328, 14472], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7692298, 0⟩, ⟨4, 0⟩, ⟨9161748, 0⟩⟩⟩,
  ⟨⟨![5088, 5814, 6660, 18438], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333338, 0⟩, ⟨8573928, 0⟩⟩⟩,
  ⟨⟨![4998, 5544, 6660, 18798], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333338, 0⟩, ⟨8573928, 0⟩⟩⟩,
  ⟨⟨![4770, 5088, 6660, 19482], 10⟩, ⟨⟨0, 5230780⟩, ⟨0, 0⟩, ⟨5076914, 0⟩, ⟨7333338, 0⟩, ⟨8573928, 0⟩⟩⟩,
  ⟨⟨![3750, 3852, 5328, 15870], 8⟩, ⟨⟨0, 7846164⟩, ⟨0, 24000000⟩, ⟨2461530, 0⟩, ⟨31333338, 0⟩, ⟨8573928, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk01_first : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk01_second : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk01_third : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk01_fourth : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk01_fifth : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0004Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5188, 5234, 5392, 12986], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![6268, 6474, 6740, 16518], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk02_first : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk02_second : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk02_third : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk02_fourth : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004Chunk02_fifth : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0004 : List (SampleRow 4) :=
  w150D4Samples0004Chunk01 ++ w150D4Samples0004Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004_first {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_first, w150D4Samples0004Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004_second {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_second, w150D4Samples0004Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004_third {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_third, w150D4Samples0004Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_fourth, w150D4Samples0004Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0004_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_fifth, w150D4Samples0004Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0005Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5812, 6246, 6740, 17202], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![5542, 6156, 6740, 17562], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4188, 4916, 5392, 14304], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4042, 4830, 5392, 14536], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333344, 0⟩, ⟨9010674, 0⟩⟩⟩,
  ⟨⟨![4086, 4882, 5392, 14440], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7692298, 0⟩, ⟨10, 0⟩, ⟨9692726, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk01_first : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk01_second : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk01_third : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk01_fourth : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk01_fifth : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0005Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5064, 5758, 6740, 18438], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333344, 0⟩, ⟨9010674, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk02_first : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk02_second : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk02_third : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk02_fourth : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005Chunk02_fifth : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0005 : List (SampleRow 4) :=
  w150D4Samples0005Chunk01 ++ w150D4Samples0005Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005_first {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_first, w150D4Samples0005Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005_second {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_second, w150D4Samples0005Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005_third {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_third, w150D4Samples0005Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_fourth, w150D4Samples0005Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0005_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_fifth, w150D4Samples0005Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0006Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4974, 5488, 6740, 18798], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333344, 0⟩, ⟨9010674, 0⟩⟩⟩,
  ⟨⟨![4746, 5032, 6740, 19482], 10⟩, ⟨⟨0, 5230780⟩, ⟨0, 0⟩, ⟨5076914, 0⟩, ⟨7333344, 0⟩, ⟨9010674, 0⟩⟩⟩,
  ⟨⟨![3734, 3820, 5392, 15854], 8⟩, ⟨⟨0, 7846164⟩, ⟨0, 24000000⟩, ⟨2461530, 0⟩, ⟨31333344, 0⟩, ⟨9010674, 0⟩⟩⟩,
  ⟨⟨![2523, 2601, 3066, 6210], 4⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666678, 0⟩, ⟨12038458, 0⟩⟩⟩,
  ⟨⟨![6163, 6401, 7342, 16094], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk01_first : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk01_second : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk01_third : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk01_fourth : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk01_fifth : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0006Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5869, 6303, 7310, 16518], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![3555, 4122, 5412, 12111], 7⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨886748, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk02_first : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk02_second : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk02_third : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk02_fourth : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006Chunk02_fifth : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0006 : List (SampleRow 4) :=
  w150D4Samples0006Chunk01 ++ w150D4Samples0006Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006_first {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_first, w150D4Samples0006Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006_second {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_second, w150D4Samples0006Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006_third {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_third, w150D4Samples0006Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_fourth, w150D4Samples0006Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0006_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_fifth, w150D4Samples0006Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0007Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5959, 6780, 8006, 18855], 11⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4530, 5223, 6828, 15819], 9⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨886748, 0⟩⟩⟩,
  ⟨⟨![4792, 5511, 6278, 15819], 9⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![3966, 4602, 5928, 14304], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨886748, 0⟩⟩⟩,
  ⟨⟨![4116, 4892, 5488, 14304], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk01_first : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk01_second : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk01_third : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk01_fourth : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk01_fifth : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0007Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4948, 5724, 7216, 18112], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨6846148, 0⟩, ⟨6444456, 0⟩, ⟨10567090, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk02_first : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk02_second : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk02_third : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk02_fourth : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007Chunk02_fifth : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0007 : List (SampleRow 4) :=
  w150D4Samples0007Chunk01 ++ w150D4Samples0007Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007_first {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_first, w150D4Samples0007Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007_second {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_second, w150D4Samples0007Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007_third {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_third, w150D4Samples0007Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_fourth, w150D4Samples0007Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0007_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_fifth, w150D4Samples0007Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0008Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3054, 3658, 4072, 10816], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨9153840, 0⟩, ⟨6444456, 0⟩, ⟨9680338, 0⟩⟩⟩,
  ⟨⟨![4893, 5359, 7310, 18438], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨6846148, 0⟩, ⟨6444456, 0⟩, ⟨10567090, 0⟩⟩⟩,
  ⟨⟨![4809, 5107, 7298, 18786], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨6846148, 0⟩, ⟨6444456, 0⟩, ⟨10567090, 0⟩⟩⟩,
  ⟨⟨![3282, 3421, 4871, 13626], 7⟩, ⟨⟨0, 5230780⟩, ⟨0, 0⟩, ⟨3923072, 0⟩, ⟨6444456, 0⟩, ⟨10567090, 0⟩⟩⟩,
  ⟨⟨![2321, 2362, 3421, 9896], 5⟩, ⟨⟨0, 7846164⟩, ⟨0, 24000000⟩, ⟨1307688, 0⟩, ⟨30444456, 0⟩, ⟨10567090, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk01_first : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk01_second : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk01_third : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk01_fourth : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk01_fifth : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0008Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3555, 3825, 5058, 9162], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨8000010, 0⟩, ⟨9551278, 0⟩⟩⟩,
  ⟨⟨![3555, 4122, 6210, 11313], 7⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![5973, 6786, 9240, 17601], 11⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk02_first : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk02_second : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk02_third : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk02_fourth : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008Chunk02_fifth : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0008 : List (SampleRow 4) :=
  w150D4Samples0008Chunk01 ++ w150D4Samples0008Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008_first {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_first, w150D4Samples0008Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008_second {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_second, w150D4Samples0008Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008_third {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_third, w150D4Samples0008Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_fourth, w150D4Samples0008Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0008_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_fifth, w150D4Samples0008Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0009Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4518, 5187, 7806, 14889], 9⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4770, 5505, 7236, 14889], 9⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![5931, 6645, 10026, 20598], 12⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![3060, 3660, 4740, 10140], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4833, 5175, 8430, 17562], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk01_first : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk01_second : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk01_third : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk01_fourth : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk01_fifth : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0009Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3768, 4008, 6732, 14292], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![2826, 3006, 4896, 10872], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨5692298, 0⟩, ⟨10, 0⟩, ⟨13141876, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk02_first : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk02_second : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk02_third : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk02_fourth : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009Chunk02_fifth : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0009 : List (SampleRow 4) :=
  w150D4Samples0009Chunk01 ++ w150D4Samples0009Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009_first {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_first, w150D4Samples0009Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009_second {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_second, w150D4Samples0009Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009_third {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_third, w150D4Samples0009Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_fourth, w150D4Samples0009Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0009_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_fifth, w150D4Samples0009Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0010Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3276, 3399, 5625, 12900], 7⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨5692298, 0⟩, ⟨10, 0⟩, ⟨13141876, 0⟩⟩⟩,
  ⟨⟨![2325, 2370, 3975, 9330], 5⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨5692298, 0⟩, ⟨10, 0⟩, ⟨13141876, 0⟩⟩⟩,
  ⟨⟨![3366, 3762, 5436, 9036], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨9551278, 0⟩⟩⟩,
  ⟨⟨![5070, 5784, 9060, 16086], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![3060, 3660, 5424, 9456], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk01_first : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk01_second : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk01_third : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk01_fourth : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk01_fifth : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0010Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4962, 5460, 9060, 16518], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4734, 5004, 9060, 17202], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4188, 4278, 8148, 15786], 9⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk02_first : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk02_second : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk02_third : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk02_fourth : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010Chunk02_fifth : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0010 : List (SampleRow 4) :=
  w150D4Samples0010Chunk01 ++ w150D4Samples0010Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010_first {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_first, w150D4Samples0010Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010_second {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_second, w150D4Samples0010Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010_third {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_third, w150D4Samples0010Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_fourth, w150D4Samples0010Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0010_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_fifth, w150D4Samples0010Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0011Chunk01 : List (SampleRow 4) := [
  ⟨⟨![1830, 1842, 3612, 7116], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![2514, 2598, 3972, 5316], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3681, 3867, 5898, 8154], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![1926, 2436, 3954, 6084], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨4775636, 0⟩⟩⟩,
  ⟨⟨![2535, 2841, 4866, 7758], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨9551278, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk01_first : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk01_second : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk01_third : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk01_fourth : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk01_fifth : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0011Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2688, 3198, 4866, 7248], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨4775636, 0⟩⟩⟩,
  ⟨⟨![2232, 2436, 3750, 5982], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨9551278, 0⟩⟩⟩,
  ⟨⟨![2385, 2487, 3954, 5574], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4905, 5403, 9630, 16062], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4797, 5079, 9618, 16506], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk02_first : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk02_second : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk02_third : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk02_fourth : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk02_fifth : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0011Chunk03 : List (SampleRow 4) := [
  ⟨⟨![3270, 3393, 6507, 12030], 7⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk03_first : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk03_second : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk03_third : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk03_fourth : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011Chunk03_fifth : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0011 : List (SampleRow 4) :=
  w150D4Samples0011Chunk01 ++ w150D4Samples0011Chunk02 ++ w150D4Samples0011Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011_first {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_first, w150D4Samples0011Chunk02_first, w150D4Samples0011Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011_second {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_second, w150D4Samples0011Chunk02_second, w150D4Samples0011Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011_third {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_third, w150D4Samples0011Chunk02_third, w150D4Samples0011Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_fourth, w150D4Samples0011Chunk02_fourth, w150D4Samples0011Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0011_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_fifth, w150D4Samples0011Chunk02_fifth, w150D4Samples0011Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0012Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2313, 2346, 4593, 8748], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![2586, 2622, 4428, 4764], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4821, 5127, 8586, 10266], 8⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4416, 4992, 8520, 10872], 8⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2382, 2892, 5274, 7452], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨4775636, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk01_first : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk01_second : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk01_third : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk01_fourth : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk01_fifth : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0012Chunk02 : List (SampleRow 4) := [
  ⟨⟨![1977, 2079, 4158, 6186], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨9551278, 0⟩⟩⟩,
  ⟨⟨![2028, 2232, 4362, 5778], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2028, 2538, 4158, 5676], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨4775636, 0⟩⟩⟩,
  ⟨⟨![2739, 3045, 5274, 6942], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3288, 3435, 7245, 11232], 7⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk02_first : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk02_second : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk02_third : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk02_fourth : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk02_fifth : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0012Chunk03 : List (SampleRow 4) := [
  ⟨⟨![2325, 2370, 5115, 8190], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk03_first : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk03_second : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk03_third : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk03_fourth : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012Chunk03_fifth : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0012 : List (SampleRow 4) :=
  w150D4Samples0012Chunk01 ++ w150D4Samples0012Chunk02 ++ w150D4Samples0012Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012_first {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_first, w150D4Samples0012Chunk02_first, w150D4Samples0012Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012_second {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_second, w150D4Samples0012Chunk02_second, w150D4Samples0012Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012_third {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_third, w150D4Samples0012Chunk02_third, w150D4Samples0012Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_fourth, w150D4Samples0012Chunk02_fourth, w150D4Samples0012Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0012_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_fifth, w150D4Samples0012Chunk02_fifth, w150D4Samples0012Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0013Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3834, 3918, 6732, 7116], 6⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4578, 5046, 8976, 10200], 8⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3036, 3636, 6744, 8184], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4092, 4884, 8976, 10848], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2934, 3330, 6732, 8604], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk01_first : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk01_second : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk01_third : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk01_fourth : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk01_fifth : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0013Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2400, 2580, 4680, 4740], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3768, 3876, 6864, 7092], 6⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![1884, 2520, 4740, 5256], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3981, 4755, 9408, 10656], 8⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk02_first : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk02_second : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk02_third : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk02_fourth : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013Chunk02_fifth : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0013 : List (SampleRow 4) :=
  w150D4Samples0013Chunk01 ++ w150D4Samples0013Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013_first {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_first, w150D4Samples0013Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013_second {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_second, w150D4Samples0013Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013_third {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_third, w150D4Samples0013Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_fourth, w150D4Samples0013Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0013_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_fifth, w150D4Samples0013Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0014Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3168, 3840, 7080, 7512], 6⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![6015, 6813, 12660, 14112], 11⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4989, 5847, 11580, 13584], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3051, 3657, 6780, 8112], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2892, 3204, 6984, 8520], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk01_first : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk01_second : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk01_third : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk01_fourth : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk01_fifth : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0014Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2898, 3534, 7428, 7740], 6⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3981, 4347, 9924, 10548], 8⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk02_first : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk02_second : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk02_third : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk02_fourth : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014Chunk02_fifth : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0014 : List (SampleRow 4) :=
  w150D4Samples0014Chunk01 ++ w150D4Samples0014Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014_first {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_first, w150D4Samples0014Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014_second {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_second, w150D4Samples0014Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014_third {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_third, w150D4Samples0014Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_fourth, w150D4Samples0014Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0014_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_fifth, w150D4Samples0014Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0015Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3126, 3738, 7284, 7452], 6⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2232, 2316, 4842, 5010], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2865, 3123, 7458, 8154], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![1884, 2004, 4920, 5592], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3897, 3984, 4008, 9711], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk01_first : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk01_second : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk01_third : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk01_fourth : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk01_fifth : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0015Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3663, 3984, 4008, 9945], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩,
  ⟨⟨![3321, 3984, 4008, 10287], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩,
  ⟨⟨![3051, 3984, 4008, 10557], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩,
  ⟨⟨![2880, 3984, 4008, 10728], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩,
  ⟨⟨![2316, 3312, 3336, 9036], 5⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨5384604, 0⟩, ⟨0, 4⟩, ⟨12998292, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk02_first : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk02_second : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk02_third : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk02_fourth : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015Chunk02_fifth : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0015 : List (SampleRow 4) :=
  w150D4Samples0015Chunk01 ++ w150D4Samples0015Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015_first {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_first, w150D4Samples0015Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015_second {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_second, w150D4Samples0015Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015_third {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_third, w150D4Samples0015Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_fourth, w150D4Samples0015Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0015_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_fifth, w150D4Samples0015Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0016Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5164, 5328, 5392, 12916], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩,
  ⟨⟨![4820, 5328, 5392, 13260], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩,
  ⟨⟨![4364, 5328, 5392, 13716], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩,
  ⟨⟨![4004, 5328, 5392, 14076], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩,
  ⟨⟨![4236, 5996, 6068, 16100], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk01_first : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk01_second : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk01_third : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk01_fourth : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk01_fifth : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0016Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2756, 3980, 4044, 10820], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨5384604, 0⟩, ⟨136000002, 0⟩, ⟨167172430, 0⟩⟩⟩,
  ⟨⟨![3792, 3996, 4548, 9264], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666670, 0⟩, ⟨11537820, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk02_first : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk02_second : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk02_third : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk02_fourth : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016Chunk02_fifth : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0016 : List (SampleRow 4) :=
  w150D4Samples0016Chunk01 ++ w150D4Samples0016Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016_first {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_first, w150D4Samples0016Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016_second {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_second, w150D4Samples0016Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016_third {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_third, w150D4Samples0016Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_fourth, w150D4Samples0016Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0016_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_fifth, w150D4Samples0016Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0017Chunk01 : List (SampleRow 4) := [
  ⟨⟨![6088, 6660, 7252, 16000], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩,
  ⟨⟨![4364, 5328, 5848, 13260], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩,
  ⟨⟨![4466, 5988, 6532, 15414], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩,
  ⟨⟨![3818, 5328, 5578, 14076], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩,
  ⟨⟨![3708, 5324, 5468, 14300], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk01_first : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk01_second : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk01_third : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk01_fourth : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk01_fifth : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0017Chunk02 : List (SampleRow 4) := [
  ⟨⟨![1832, 2648, 2712, 7208], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 133384622⟩, ⟨138666670, 0⟩, ⟨166133974, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk02_first : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk02_second : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk02_third : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk02_fourth : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017Chunk02_fifth : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0017 : List (SampleRow 4) :=
  w150D4Samples0017Chunk01 ++ w150D4Samples0017Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017_first {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_first, w150D4Samples0017Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017_second {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_second, w150D4Samples0017Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017_third {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_third, w150D4Samples0017Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_fourth, w150D4Samples0017Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0017_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_fifth, w150D4Samples0017Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0018Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4716, 5328, 6744, 12012], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨8000000, 0⟩, ⟨9050640, 0⟩⟩⟩,
  ⟨⟨![4482, 5988, 7542, 14388], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3330, 4656, 5640, 11574], 7⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1836, 2652, 3156, 6756], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2628, 2676, 3636, 5460], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk01_first : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk01_second : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk01_third : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk01_fourth : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk01_fifth : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0018Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3336, 4008, 5448, 8808], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![3360, 3984, 5424, 8832], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨12737820, 0⟩⟩⟩,
  ⟨⟨![1836, 2652, 3612, 6300], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨3687178, 0⟩⟩⟩,
  ⟨⟨![3780, 3996, 5904, 7920], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk02_first : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk02_second : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk02_third : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk02_fourth : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018Chunk02_fifth : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0018 : List (SampleRow 4) :=
  w150D4Samples0018Chunk01 ++ w150D4Samples0018Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018_first {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_first, w150D4Samples0018Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018_second {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_second, w150D4Samples0018Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018_third {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_third, w150D4Samples0018Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_fourth, w150D4Samples0018Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0018_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_fifth, w150D4Samples0018Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0019Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3630, 4008, 5778, 8184], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![4896, 5328, 7728, 10848], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4236, 5328, 7704, 11532], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![3876, 3996, 6612, 7116], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![5952, 6660, 10668, 12720], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk01_first : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk01_second : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk01_third : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk01_fourth : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk01_fifth : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0019Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3030, 4008, 6378, 8184], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![4104, 5328, 8520, 10848], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk02_first : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk02_second : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk02_third : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk02_fourth : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019Chunk02_fifth : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0019 : List (SampleRow 4) :=
  w150D4Samples0019Chunk01 ++ w150D4Samples0019Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019_first {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_first, w150D4Samples0019Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019_second {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_second, w150D4Samples0019Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019_third {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_third, w150D4Samples0019Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_fourth, w150D4Samples0019Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0019_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_fifth, w150D4Samples0019Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0020Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2928, 3996, 6276, 8400], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![5088, 5328, 8976, 9408], 8⟩, ⟨⟨11115380, 0⟩, ⟨16000000, 0⟩, ⟨11115376, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![5214, 6666, 11226, 12894], 10⟩, ⟨⟨11115380, 0⟩, ⟨16000000, 0⟩, ⟨11115376, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3678, 5322, 8970, 10830], 8⟩, ⟨⟨1576918, 0⟩, ⟨0, 0⟩, ⟨1576918, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4248, 4668, 8070, 8214], 7⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk01_first : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk01_second : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk01_third : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk01_fourth : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk01_fifth : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0020Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3792, 3984, 6792, 7032], 6⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4092, 5328, 9336, 10044], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk02_first : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk02_second : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk02_third : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk02_fourth : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020Chunk02_fifth : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0020 : List (SampleRow 4) :=
  w150D4Samples0020Chunk01 ++ w150D4Samples0020Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020_first {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_first, w150D4Samples0020Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020_second {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_second, w150D4Samples0020Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020_third {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_third, w150D4Samples0020Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_fourth, w150D4Samples0020Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0020_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_fifth, w150D4Samples0020Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0021Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4098, 5310, 9054, 10338], 8⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1830, 2646, 4518, 5406], 4⟩, ⟨⟨3999996, 0⟩, ⟨0, 0⟩, ⟨3999996, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2892, 3996, 7278, 7434], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3849, 4040, 4048, 9663], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩,
  ⟨⟨![3567, 4040, 4048, 9945], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk01_first : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk01_second : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk01_third : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk01_fourth : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk01_fifth : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0021Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3225, 4040, 4048, 10287], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩,
  ⟨⟨![2955, 4040, 4048, 10557], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩,
  ⟨⟨![2796, 4040, 4048, 10716], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩,
  ⟨⟨![3776, 4044, 4532, 9248], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666676, 0⟩, ⟨17005978, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk02_first : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk02_second : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk02_third : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk02_fourth : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021Chunk02_fifth : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Samples0021 : List (SampleRow 4) :=
  w150D4Samples0021Chunk01 ++ w150D4Samples0021Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021_first {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_first, w150D4Samples0021Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021_second {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_second, w150D4Samples0021Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021_third {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_third, w150D4Samples0021Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_fourth, w150D4Samples0021Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Samples0021_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_fifth, w150D4Samples0021Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
