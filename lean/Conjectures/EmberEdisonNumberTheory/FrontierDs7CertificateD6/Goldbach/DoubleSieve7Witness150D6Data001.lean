import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data001 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0001Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4599, 6080, 6236, 6314, 6366, 6405], 10⟩, ⟨⟨0, 143077040⟩, ⟨0, 240000000⟩, ⟨0, 66153950⟩, ⟨120000130, 0⟩, ⟨80256330, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk01_first : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk01_second : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk01_third : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk01_fourth : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk01_fifth : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0001Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2827, 3544, 3700, 3778, 3830, 3921], 6⟩, ⟨⟨0, 153538576⟩, ⟨0, 240000000⟩, ⟨0, 75384718⟩, ⟨101333466, 0⟩, ⟨86666586, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk02_first : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk02_second : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk02_third : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk02_fourth : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk02_fifth : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0001Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4843, 5833, 6097, 6229, 6455, 6543], 10⟩, ⟨⟨0, 164000112⟩, ⟨0, 240000000⟩, ⟨0, 84615486⟩, ⟨82666802, 0⟩, ⟨93076842, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk03_first : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk03_second : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk03_third : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk03_fourth : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001Chunk03_fifth : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0001 : List (SampleRow 6) :=
  w150D6Samples0001Chunk01 ++ w150D6Samples0001Chunk02 ++ w150D6Samples0001Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001_first {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_first, w150D6Samples0001Chunk02_first, w150D6Samples0001Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001_second {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_second, w150D6Samples0001Chunk02_second, w150D6Samples0001Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001_third {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_third, w150D6Samples0001Chunk02_third, w150D6Samples0001Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_fourth, w150D6Samples0001Chunk02_fourth, w150D6Samples0001Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0001_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_fifth, w150D6Samples0001Chunk02_fifth, w150D6Samples0001Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0002Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3006, 3492, 3600, 3654, 3906, 3942], 6⟩, ⟨⟨0, 164000112⟩, ⟨0, 240000000⟩, ⟨0, 84615486⟩, ⟨82666802, 0⟩, ⟨93076842, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk01_first : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk01_second : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk01_third : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk01_fourth : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk01_fifth : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0002Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3222, 3276, 3384, 3861, 3915, 3942], 6⟩, ⟨⟨0, 164000112⟩, ⟨0, 240000000⟩, ⟨0, 84615486⟩, ⟨82666802, 0⟩, ⟨93076842, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk02_first : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk02_second : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk02_third : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk02_fourth : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002Chunk02_fifth : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0002 : List (SampleRow 6) :=
  w150D6Samples0002Chunk01 ++ w150D6Samples0002Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002_first {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_first, w150D6Samples0002Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002_second {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_second, w150D6Samples0002Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002_third {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_third, w150D6Samples0002Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_fourth, w150D6Samples0002Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0002_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_fifth, w150D6Samples0002Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0003Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8055, 9207, 9603, 10125, 10239, 10371], 16⟩, ⟨⟨0, 174461648⟩, ⟨0, 240000000⟩, ⟨0, 93846254⟩, ⟨64000138, 0⟩, ⟨99487098, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003Chunk01_first : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003Chunk01_second : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003Chunk01_third : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003Chunk01_fourth : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003Chunk01_fifth : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0003 : List (SampleRow 6) :=
  w150D6Samples0003Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003_first {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003_second {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003_third {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0003_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0004Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7220, 8044, 8284, 8752, 9010, 9090], 14⟩, ⟨⟨0, 174461648⟩, ⟨0, 240000000⟩, ⟨0, 93846254⟩, ⟨64000138, 0⟩, ⟨99487098, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk01_first : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk01_second : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk01_third : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk01_fourth : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk01_fifth : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0004Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5240, 5722, 5854, 6325, 6391, 6468], 10⟩, ⟨⟨0, 174461648⟩, ⟨0, 240000000⟩, ⟨0, 93846254⟩, ⟨64000138, 0⟩, ⟨99487098, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk02_first : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk02_second : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk02_third : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk02_fourth : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004Chunk02_fifth : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0004 : List (SampleRow 6) :=
  w150D6Samples0004Chunk01 ++ w150D6Samples0004Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004_first {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_first, w150D6Samples0004Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004_second {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_second, w150D6Samples0004Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004_third {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_third, w150D6Samples0004Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_fourth, w150D6Samples0004Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0004_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_fifth, w150D6Samples0004Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0005Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7398, 7866, 8106, 8910, 9030, 9090], 14⟩, ⟨⟨0, 174461648⟩, ⟨0, 240000000⟩, ⟨0, 93846254⟩, ⟨64000138, 0⟩, ⟨99487098, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005Chunk01_first : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005Chunk01_second : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005Chunk01_third : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005Chunk01_fourth : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005Chunk01_fifth : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0005 : List (SampleRow 6) :=
  w150D6Samples0005Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005_first {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005_second {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005_third {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0005_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0006Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8209, 9095, 9758, 10058, 10148, 10332], 16⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006Chunk01_first : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006Chunk01_second : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006Chunk01_third : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006Chunk01_fourth : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006Chunk01_fifth : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0006 : List (SampleRow 6) :=
  w150D6Samples0006Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006_first {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006_second {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006_third {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0006_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0007Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8388, 9072, 9603, 9927, 10239, 10371], 16⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007Chunk01_first : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007Chunk01_second : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007Chunk01_third : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007Chunk01_fourth : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007Chunk01_fifth : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0007 : List (SampleRow 6) :=
  w150D6Samples0007Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007_first {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007_second {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007_third {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0007_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0008Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7446, 7890, 8337, 8757, 8901, 9069], 14⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008Chunk01_first : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008Chunk01_second : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008Chunk01_third : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008Chunk01_fourth : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008Chunk01_fifth : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0008 : List (SampleRow 6) :=
  w150D6Samples0008Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008_first {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008_second {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008_third {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0008_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0009Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8568, 8892, 9423, 10074, 10272, 10371], 16⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk01_first : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk01_second : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk01_third : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk01_fourth : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk01_fifth : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0009Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3244, 3296, 3661, 3700, 3778, 3921], 6⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk02_first : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk02_second : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk02_third : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk02_fourth : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009Chunk02_fifth : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0009 : List (SampleRow 6) :=
  w150D6Samples0009Chunk01 ++ w150D6Samples0009Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009_first {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_first, w150D6Samples0009Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009_second {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_second, w150D6Samples0009Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009_third {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_third, w150D6Samples0009Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_fourth, w150D6Samples0009Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0009_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_fifth, w150D6Samples0009Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0010Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7453, 8279, 8366, 8642, 8708, 8952], 14⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010Chunk01_first : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010Chunk01_second : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010Chunk01_third : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010Chunk01_fourth : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010Chunk01_fifth : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0010 : List (SampleRow 6) :=
  w150D6Samples0010Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010_first {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010_second {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010_third {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0010_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0011Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8658, 9330, 9441, 9741, 10119, 10311], 16⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011Chunk01_first : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011Chunk01_second : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011Chunk01_third : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011Chunk01_fourth : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011Chunk01_fifth : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0011 : List (SampleRow 6) :=
  w150D6Samples0011Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011_first {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011_second {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011_third {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0011_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0012Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8766, 9246, 9381, 9822, 10056, 10329], 16⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012Chunk01_first : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012Chunk01_second : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012Chunk01_third : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012Chunk01_fourth : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012Chunk01_fifth : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0012 : List (SampleRow 6) :=
  w150D6Samples0012Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012_first {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012_second {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012_third {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0012_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0013Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8844, 9144, 9255, 9879, 10167, 10311], 16⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013Chunk01_first : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013Chunk01_second : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013Chunk01_third : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013Chunk01_fourth : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013Chunk01_fifth : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0013 : List (SampleRow 6) :=
  w150D6Samples0013Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013_first {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013_second {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013_third {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0013_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0014Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5614, 5726, 5941, 6025, 6193, 6501], 10⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk01_first : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk01_second : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk01_third : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk01_fourth : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk01_fifth : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0014Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3438, 3498, 3528, 3573, 3663, 3900], 6⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk02_first : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk02_second : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk02_third : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk02_fourth : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014Chunk02_fifth : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0014 : List (SampleRow 6) :=
  w150D6Samples0014Chunk01 ++ w150D6Samples0014Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014_first {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_first, w150D6Samples0014Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014_second {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_second, w150D6Samples0014Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014_third {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_third, w150D6Samples0014Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_fourth, w150D6Samples0014Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0014_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_fifth, w150D6Samples0014Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0015Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4668, 5817, 6141, 6303, 6411, 6660], 10⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 85846254⟩, ⟨101333424, 0⟩, ⟨95611044, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015Chunk01_first : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015Chunk01_second : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015Chunk01_third : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015Chunk01_fourth : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015Chunk01_fifth : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0015 : List (SampleRow 6) :=
  w150D6Samples0015Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015_first {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015_second {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015_third {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0015_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0016Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7632, 9168, 9744, 10032, 10368, 10656], 16⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 93077022⟩, ⟨80000092, 0⟩, ⟨101006556, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016Chunk01_first : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016Chunk01_second : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016Chunk01_third : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016Chunk01_fourth : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016Chunk01_fifth : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0016 : List (SampleRow 6) :=
  w150D6Samples0016Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016_first {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016_second {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016_third {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0016_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0017Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4950, 5748, 6000, 6126, 6516, 6660], 10⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 92461638⟩, ⟨82666758, 0⟩, ⟨101423008, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk01_first : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk01_second : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk01_third : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk01_fourth : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk01_fifth : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0017Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5300, 5420, 5660, 6420, 6540, 6660], 10⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 92461638⟩, ⟨82666758, 0⟩, ⟨101423008, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk02_first : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk02_second : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk02_third : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk02_fourth : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017Chunk02_fifth : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0017 : List (SampleRow 6) :=
  w150D6Samples0017Chunk01 ++ w150D6Samples0017Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017_first {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_first, w150D6Samples0017Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017_second {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_second, w150D6Samples0017Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017_third {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_third, w150D6Samples0017Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_fourth, w150D6Samples0017Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0017_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_fifth, w150D6Samples0017Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0018Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8712, 10080, 10944, 11484, 11592, 11988], 18⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 100307790⟩, ⟨58666760, 0⟩, ⟨106402068, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018Chunk01_first : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018Chunk01_second : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018Chunk01_third : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018Chunk01_fourth : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018Chunk01_fifth : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0018 : List (SampleRow 6) :=
  w150D6Samples0018Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018_first {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018_second {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018_third {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0018_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0019Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8034, 9012, 9552, 9966, 10380, 10656], 16⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99692406⟩, ⟨61333426, 0⟩, ⟨106818520, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019Chunk01_first : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019Chunk01_second : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019Chunk01_third : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019Chunk01_fourth : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019Chunk01_fifth : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0019 : List (SampleRow 6) :=
  w150D6Samples0019Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019_first {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019_second {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019_third {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0019_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0020Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6642, 7218, 7650, 8199, 8415, 8676], 13⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99077022⟩, ⟨64000092, 0⟩, ⟨107234972, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020Chunk01_first : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020Chunk01_second : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020Chunk01_third : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020Chunk01_fourth : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020Chunk01_fifth : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0020 : List (SampleRow 6) :=
  w150D6Samples0020Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020_first {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020_second {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020_third {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0020_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0021Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8340, 8742, 9258, 10173, 10431, 10656], 16⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99692406⟩, ⟨61333426, 0⟩, ⟨106818520, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021Chunk01_first : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021Chunk01_second : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021Chunk01_third : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021Chunk01_fourth : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021Chunk01_fifth : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0021 : List (SampleRow 6) :=
  w150D6Samples0021Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021_first {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021_second {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021_third {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0021_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0022Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7908, 8760, 10020, 10092, 10164, 10656], 16⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 107538558⟩, ⟨37333428, 0⟩, ⟨111797580, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022Chunk01_first : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022Chunk01_second : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022Chunk01_third : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022Chunk01_fourth : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022Chunk01_fifth : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0022 : List (SampleRow 6) :=
  w150D6Samples0022Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022_first {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022_second {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022_third {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0022_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0023Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9252, 9972, 10944, 11052, 11592, 11988], 18⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 106923174⟩, ⟨40000094, 0⟩, ⟨112214032, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023Chunk01_first : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023Chunk01_second : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023Chunk01_third : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023Chunk01_fourth : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023Chunk01_fifth : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0023 : List (SampleRow 6) :=
  w150D6Samples0023Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023_first {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023_second {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023_third {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0023_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0024Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10482, 10926, 12006, 12393, 12849, 13344], 20⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 106307790⟩, ⟨42666760, 0⟩, ⟨112630484, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024Chunk01_first : w150D6Samples0024Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024Chunk01_second : w150D6Samples0024Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024Chunk01_third : w150D6Samples0024Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024Chunk01_fourth : w150D6Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024Chunk01_fifth : w150D6Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0024 : List (SampleRow 6) :=
  w150D6Samples0024Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024_first {row : SampleRow 6} (h : row ∈ w150D6Samples0024) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0024.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0024, List.all_append, Bool.and_self,
      w150D6Samples0024Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024_second {row : SampleRow 6} (h : row ∈ w150D6Samples0024) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0024.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0024, List.all_append, Bool.and_self,
      w150D6Samples0024Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024_third {row : SampleRow 6} (h : row ∈ w150D6Samples0024) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0024.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0024, List.all_append, Bool.and_self,
      w150D6Samples0024Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0024) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0024.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0024, List.all_append, Bool.and_self,
      w150D6Samples0024Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0024_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0024) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0024.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0024, List.all_append, Bool.and_self,
      w150D6Samples0024Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0025Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9576, 9684, 10620, 11259, 11673, 11988], 18⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 106923174⟩, ⟨40000094, 0⟩, ⟨112214032, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025Chunk01_first : w150D6Samples0025Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025Chunk01_second : w150D6Samples0025Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025Chunk01_third : w150D6Samples0025Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025Chunk01_fourth : w150D6Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025Chunk01_fifth : w150D6Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0025 : List (SampleRow 6) :=
  w150D6Samples0025Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025_first {row : SampleRow 6} (h : row ∈ w150D6Samples0025) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0025.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0025, List.all_append, Bool.and_self,
      w150D6Samples0025Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025_second {row : SampleRow 6} (h : row ∈ w150D6Samples0025) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0025.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0025, List.all_append, Bool.and_self,
      w150D6Samples0025Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025_third {row : SampleRow 6} (h : row ∈ w150D6Samples0025) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0025.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0025, List.all_append, Bool.and_self,
      w150D6Samples0025Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0025) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0025.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0025, List.all_append, Bool.and_self,
      w150D6Samples0025Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0025_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0025) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0025.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0025, List.all_append, Bool.and_self,
      w150D6Samples0025Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0026Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7416, 7560, 8508, 8622, 8946, 9348], 14⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 105692406⟩, ⟨45333426, 0⟩, ⟨113046936, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026Chunk01_first : w150D6Samples0026Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026Chunk01_second : w150D6Samples0026Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026Chunk01_third : w150D6Samples0026Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026Chunk01_fourth : w150D6Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026Chunk01_fifth : w150D6Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0026 : List (SampleRow 6) :=
  w150D6Samples0026Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026_first {row : SampleRow 6} (h : row ∈ w150D6Samples0026) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0026.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0026, List.all_append, Bool.and_self,
      w150D6Samples0026Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026_second {row : SampleRow 6} (h : row ∈ w150D6Samples0026) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0026.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0026, List.all_append, Bool.and_self,
      w150D6Samples0026Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026_third {row : SampleRow 6} (h : row ∈ w150D6Samples0026) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0026.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0026, List.all_append, Bool.and_self,
      w150D6Samples0026Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0026) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0026.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0026, List.all_append, Bool.and_self,
      w150D6Samples0026Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0026_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0026) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0026.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0026, List.all_append, Bool.and_self,
      w150D6Samples0026Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0027Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5220, 5976, 6012, 6048, 6084, 6660], 10⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 114769326⟩, ⟨16000096, 0⟩, ⟨117193092, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027Chunk01_first : w150D6Samples0027Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027Chunk01_second : w150D6Samples0027Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027Chunk01_third : w150D6Samples0027Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027Chunk01_fourth : w150D6Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027Chunk01_fifth : w150D6Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0027 : List (SampleRow 6) :=
  w150D6Samples0027Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027_first {row : SampleRow 6} (h : row ∈ w150D6Samples0027) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0027.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0027, List.all_append, Bool.and_self,
      w150D6Samples0027Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027_second {row : SampleRow 6} (h : row ∈ w150D6Samples0027) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0027.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0027, List.all_append, Bool.and_self,
      w150D6Samples0027Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027_third {row : SampleRow 6} (h : row ∈ w150D6Samples0027) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0027.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0027, List.all_append, Bool.and_self,
      w150D6Samples0027Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0027) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0027.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0027, List.all_append, Bool.and_self,
      w150D6Samples0027Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0027_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0027) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0027.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0027, List.all_append, Bool.and_self,
      w150D6Samples0027Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0028Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8604, 9324, 9396, 9468, 10152, 10656], 16⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 114153942⟩, ⟨18666762, 0⟩, ⟨117609544, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028Chunk01_first : w150D6Samples0028Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028Chunk01_second : w150D6Samples0028Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028Chunk01_third : w150D6Samples0028Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028Chunk01_fourth : w150D6Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028Chunk01_fifth : w150D6Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0028 : List (SampleRow 6) :=
  w150D6Samples0028Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028_first {row : SampleRow 6} (h : row ∈ w150D6Samples0028) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0028.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0028, List.all_append, Bool.and_self,
      w150D6Samples0028Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028_second {row : SampleRow 6} (h : row ∈ w150D6Samples0028) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0028.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0028, List.all_append, Bool.and_self,
      w150D6Samples0028Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028_third {row : SampleRow 6} (h : row ∈ w150D6Samples0028) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0028.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0028, List.all_append, Bool.and_self,
      w150D6Samples0028Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0028) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0028.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0028, List.all_append, Bool.and_self,
      w150D6Samples0028Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0028_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0028) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0028.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0028, List.all_append, Bool.and_self,
      w150D6Samples0028Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0029Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11520, 12036, 12156, 12582, 13302, 14004], 21⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 113538558⟩, ⟨21333428, 0⟩, ⟨118025996, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029Chunk01_first : w150D6Samples0029Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029Chunk01_second : w150D6Samples0029Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029Chunk01_third : w150D6Samples0029Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029Chunk01_fourth : w150D6Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029Chunk01_fifth : w150D6Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0029 : List (SampleRow 6) :=
  w150D6Samples0029Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029_first {row : SampleRow 6} (h : row ∈ w150D6Samples0029) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0029.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0029, List.all_append, Bool.and_self,
      w150D6Samples0029Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029_second {row : SampleRow 6} (h : row ∈ w150D6Samples0029) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0029.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0029, List.all_append, Bool.and_self,
      w150D6Samples0029Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029_third {row : SampleRow 6} (h : row ∈ w150D6Samples0029) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0029.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0029, List.all_append, Bool.and_self,
      w150D6Samples0029Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0029) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0029.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0029, List.all_append, Bool.and_self,
      w150D6Samples0029Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0029_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0029) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0029.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0029, List.all_append, Bool.and_self,
      w150D6Samples0029Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
