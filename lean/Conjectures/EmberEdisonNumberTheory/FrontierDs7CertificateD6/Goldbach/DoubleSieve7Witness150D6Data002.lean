import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data002 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0030Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8928, 9000, 9072, 9678, 10266, 10656], 16⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 114153942⟩, ⟨18666762, 0⟩, ⟨117609544, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030Chunk01_first : w150D6Samples0030Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030Chunk01_second : w150D6Samples0030Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030Chunk01_third : w150D6Samples0030Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030Chunk01_fourth : w150D6Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030Chunk01_fifth : w150D6Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0030 : List (SampleRow 6) :=
  w150D6Samples0030Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030_first {row : SampleRow 6} (h : row ∈ w150D6Samples0030) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0030.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0030, List.all_append, Bool.and_self,
      w150D6Samples0030Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030_second {row : SampleRow 6} (h : row ∈ w150D6Samples0030) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0030.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0030, List.all_append, Bool.and_self,
      w150D6Samples0030Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030_third {row : SampleRow 6} (h : row ∈ w150D6Samples0030) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0030.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0030, List.all_append, Bool.and_self,
      w150D6Samples0030Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0030) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0030.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0030, List.all_append, Bool.and_self,
      w150D6Samples0030Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0030_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0030) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0030.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0030, List.all_append, Bool.and_self,
      w150D6Samples0030Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0031Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11106, 11382, 11688, 11901, 12579, 13344], 20⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 112923174⟩, ⟨24000094, 0⟩, ⟨118442448, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031Chunk01_first : w150D6Samples0031Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031Chunk01_second : w150D6Samples0031Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031Chunk01_third : w150D6Samples0031Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031Chunk01_fourth : w150D6Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031Chunk01_fifth : w150D6Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0031 : List (SampleRow 6) :=
  w150D6Samples0031Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031_first {row : SampleRow 6} (h : row ∈ w150D6Samples0031) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0031.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0031, List.all_append, Bool.and_self,
      w150D6Samples0031Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031_second {row : SampleRow 6} (h : row ∈ w150D6Samples0031) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0031.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0031, List.all_append, Bool.and_self,
      w150D6Samples0031Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031_third {row : SampleRow 6} (h : row ∈ w150D6Samples0031) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0031.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0031, List.all_append, Bool.and_self,
      w150D6Samples0031Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0031) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0031.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0031, List.all_append, Bool.and_self,
      w150D6Samples0031Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0031_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0031) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0031.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0031, List.all_append, Bool.and_self,
      w150D6Samples0031Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0032Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9675, 9819, 9891, 10002, 10449, 11364], 17⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666760, 0⟩, ⟨118858900, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032Chunk01_first : w150D6Samples0032Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032Chunk01_second : w150D6Samples0032Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032Chunk01_third : w150D6Samples0032Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032Chunk01_fourth : w150D6Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032Chunk01_fifth : w150D6Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0032 : List (SampleRow 6) :=
  w150D6Samples0032Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032_first {row : SampleRow 6} (h : row ∈ w150D6Samples0032) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0032.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0032, List.all_append, Bool.and_self,
      w150D6Samples0032Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032_second {row : SampleRow 6} (h : row ∈ w150D6Samples0032) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0032.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0032, List.all_append, Bool.and_self,
      w150D6Samples0032Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032_third {row : SampleRow 6} (h : row ∈ w150D6Samples0032) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0032.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0032, List.all_append, Bool.and_self,
      w150D6Samples0032Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0032) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0032.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0032, List.all_append, Bool.and_self,
      w150D6Samples0032Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0032_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0032) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0032.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0032, List.all_append, Bool.and_self,
      w150D6Samples0032Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0033Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6612, 8189, 8529, 8699, 8927, 9444], 14⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 85846254⟩, ⟨101333454, 0⟩, ⟨93427266, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033Chunk01_first : w150D6Samples0033Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033Chunk01_second : w150D6Samples0033Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033Chunk01_third : w150D6Samples0033Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033Chunk01_fourth : w150D6Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033Chunk01_fifth : w150D6Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0033 : List (SampleRow 6) :=
  w150D6Samples0033Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033_first {row : SampleRow 6} (h : row ∈ w150D6Samples0033) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0033.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0033, List.all_append, Bool.and_self,
      w150D6Samples0033Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033_second {row : SampleRow 6} (h : row ∈ w150D6Samples0033) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0033.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0033, List.all_append, Bool.and_self,
      w150D6Samples0033Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033_third {row : SampleRow 6} (h : row ∈ w150D6Samples0033) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0033.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0033, List.all_append, Bool.and_self,
      w150D6Samples0033Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0033) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0033.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0033, List.all_append, Bool.and_self,
      w150D6Samples0033Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0033_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0033) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0033.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0033, List.all_append, Bool.and_self,
      w150D6Samples0033Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0034Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9528, 11504, 12144, 12464, 12872, 13488], 20⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 93077022⟩, ⟨80000122, 0⟩, ⟨98917010, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034Chunk01_first : w150D6Samples0034Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034Chunk01_second : w150D6Samples0034Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034Chunk01_third : w150D6Samples0034Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034Chunk01_fourth : w150D6Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034Chunk01_fifth : w150D6Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0034 : List (SampleRow 6) :=
  w150D6Samples0034Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034_first {row : SampleRow 6} (h : row ∈ w150D6Samples0034) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0034.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0034, List.all_append, Bool.and_self,
      w150D6Samples0034Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034_second {row : SampleRow 6} (h : row ∈ w150D6Samples0034) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0034.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0034, List.all_append, Bool.and_self,
      w150D6Samples0034Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034_third {row : SampleRow 6} (h : row ∈ w150D6Samples0034) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0034.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0034, List.all_append, Bool.and_self,
      w150D6Samples0034Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0034) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0034.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0034, List.all_append, Bool.and_self,
      w150D6Samples0034Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0034_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0034) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0034.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0034, List.all_append, Bool.and_self,
      w150D6Samples0034Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0035Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4910, 5700, 6000, 6150, 6500, 6740], 10⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 92461638⟩, ⟨82666788, 0⟩, ⟨98147352, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk01_first : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk01_second : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk01_third : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk01_fourth : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk01_fifth : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0035Chunk02 : List (SampleRow 6) := [
  ⟨⟨![6332, 6468, 6740, 7716, 7852, 8092], 12⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 92461638⟩, ⟨82666788, 0⟩, ⟨98147352, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk02_first : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk02_second : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk02_third : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk02_fourth : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035Chunk02_fifth : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0035 : List (SampleRow 6) :=
  w150D6Samples0035Chunk01 ++ w150D6Samples0035Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035_first {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_first, w150D6Samples0035Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035_second {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_second, w150D6Samples0035Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035_third {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_third, w150D6Samples0035Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_fourth, w150D6Samples0035Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0035_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_fifth, w150D6Samples0035Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0036Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10712, 12400, 13360, 13916, 13976, 14836], 22⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 100307790⟩, ⟨58666790, 0⟩, ⟨104406754, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036Chunk01_first : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036Chunk01_second : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036Chunk01_third : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036Chunk01_fourth : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036Chunk01_fifth : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0036 : List (SampleRow 6) :=
  w150D6Samples0036Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036_first {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036_second {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036_third {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0036_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0037Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9010, 10148, 10768, 11174, 11564, 12136], 18⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99692406⟩, ⟨61333456, 0⟩, ⟨103637096, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037Chunk01_first : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037Chunk01_second : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037Chunk01_third : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037Chunk01_fourth : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037Chunk01_fifth : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0037 : List (SampleRow 6) :=
  w150D6Samples0037Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037_first {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037_second {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037_third {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0037_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0038Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9164, 10006, 10618, 11285, 11591, 12136], 18⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99077022⟩, ⟨64000122, 0⟩, ⟨102867438, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038Chunk01_first : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038Chunk01_second : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038Chunk01_third : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038Chunk01_fourth : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038Chunk01_fifth : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0038 : List (SampleRow 6) :=
  w150D6Samples0038Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038_first {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038_second {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038_third {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0038_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0039Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8324, 8686, 9250, 10137, 10419, 10784], 16⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99692406⟩, ⟨61333456, 0⟩, ⟨103637096, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039Chunk01_first : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039Chunk01_second : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039Chunk01_third : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039Chunk01_fourth : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039Chunk01_fifth : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0039 : List (SampleRow 6) :=
  w150D6Samples0039Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039_first {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039_second {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039_third {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0039_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0040Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10956, 12296, 13652, 13708, 13748, 14840], 22⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 107538558⟩, ⟨37333458, 0⟩, ⟨109896498, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040Chunk01_first : w150D6Samples0040Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040Chunk01_second : w150D6Samples0040Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040Chunk01_third : w150D6Samples0040Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040Chunk01_fourth : w150D6Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040Chunk01_fifth : w150D6Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0040 : List (SampleRow 6) :=
  w150D6Samples0040Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040_first {row : SampleRow 6} (h : row ∈ w150D6Samples0040) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0040.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0040, List.all_append, Bool.and_self,
      w150D6Samples0040Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040_second {row : SampleRow 6} (h : row ∈ w150D6Samples0040) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0040.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0040, List.all_append, Bool.and_self,
      w150D6Samples0040Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040_third {row : SampleRow 6} (h : row ∈ w150D6Samples0040) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0040.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0040, List.all_append, Bool.and_self,
      w150D6Samples0040Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0040) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0040.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0040, List.all_append, Bool.and_self,
      w150D6Samples0040Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0040_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0040) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0040.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0040, List.all_append, Bool.and_self,
      w150D6Samples0040Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0041Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11268, 12324, 13360, 13436, 13976, 14836], 22⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 106923174⟩, ⟨40000124, 0⟩, ⟨109126840, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041Chunk01_first : w150D6Samples0041Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041Chunk01_second : w150D6Samples0041Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041Chunk01_third : w150D6Samples0041Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041Chunk01_fourth : w150D6Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041Chunk01_fifth : w150D6Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0041 : List (SampleRow 6) :=
  w150D6Samples0041Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041_first {row : SampleRow 6} (h : row ∈ w150D6Samples0041) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0041.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0041, List.all_append, Bool.and_self,
      w150D6Samples0041Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041_second {row : SampleRow 6} (h : row ∈ w150D6Samples0041) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0041.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0041, List.all_append, Bool.and_self,
      w150D6Samples0041Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041_third {row : SampleRow 6} (h : row ∈ w150D6Samples0041) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0041.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0041, List.all_append, Bool.and_self,
      w150D6Samples0041Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0041) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0041.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0041, List.all_append, Bool.and_self,
      w150D6Samples0041Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0041_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0041) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0041.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0041, List.all_append, Bool.and_self,
      w150D6Samples0041Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0042Chunk01 : List (SampleRow 6) := [
  ⟨⟨![14586, 15398, 16798, 17253, 17885, 18880], 28⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 106307790⟩, ⟨42666790, 0⟩, ⟨108357182, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042Chunk01_first : w150D6Samples0042Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042Chunk01_second : w150D6Samples0042Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042Chunk01_third : w150D6Samples0042Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042Chunk01_fourth : w150D6Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042Chunk01_fifth : w150D6Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0042 : List (SampleRow 6) :=
  w150D6Samples0042Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042_first {row : SampleRow 6} (h : row ∈ w150D6Samples0042) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0042.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0042, List.all_append, Bool.and_self,
      w150D6Samples0042Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042_second {row : SampleRow 6} (h : row ∈ w150D6Samples0042) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0042.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0042, List.all_append, Bool.and_self,
      w150D6Samples0042Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042_third {row : SampleRow 6} (h : row ∈ w150D6Samples0042) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0042.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0042, List.all_append, Bool.and_self,
      w150D6Samples0042Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0042) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0042.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0042, List.all_append, Bool.and_self,
      w150D6Samples0042Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0042_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0042) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0042.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0042, List.all_append, Bool.and_self,
      w150D6Samples0042Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0043Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9576, 9636, 10572, 11223, 11661, 12132], 18⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 106923174⟩, ⟨40000124, 0⟩, ⟨109126840, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043Chunk01_first : w150D6Samples0043Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043Chunk01_second : w150D6Samples0043Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043Chunk01_third : w150D6Samples0043Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043Chunk01_fourth : w150D6Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043Chunk01_fifth : w150D6Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0043 : List (SampleRow 6) :=
  w150D6Samples0043Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043_first {row : SampleRow 6} (h : row ∈ w150D6Samples0043) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0043.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0043, List.all_append, Bool.and_self,
      w150D6Samples0043Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043_second {row : SampleRow 6} (h : row ∈ w150D6Samples0043) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0043.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0043, List.all_append, Bool.and_self,
      w150D6Samples0043Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043_third {row : SampleRow 6} (h : row ∈ w150D6Samples0043) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0043.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0043, List.all_append, Bool.and_self,
      w150D6Samples0043Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0043) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0043.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0043, List.all_append, Bool.and_self,
      w150D6Samples0043Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0043_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0043) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0043.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0043, List.all_append, Bool.and_self,
      w150D6Samples0043Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0044Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11608, 11952, 13328, 13490, 13986, 14836], 22⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 105692406⟩, ⟨45333456, 0⟩, ⟨107587524, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044Chunk01_first : w150D6Samples0044Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044Chunk01_second : w150D6Samples0044Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044Chunk01_third : w150D6Samples0044Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044Chunk01_fourth : w150D6Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044Chunk01_fifth : w150D6Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0044 : List (SampleRow 6) :=
  w150D6Samples0044Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044_first {row : SampleRow 6} (h : row ∈ w150D6Samples0044) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0044.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0044, List.all_append, Bool.and_self,
      w150D6Samples0044Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044_second {row : SampleRow 6} (h : row ∈ w150D6Samples0044) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0044.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0044, List.all_append, Bool.and_self,
      w150D6Samples0044Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044_third {row : SampleRow 6} (h : row ∈ w150D6Samples0044) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0044.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0044, List.all_append, Bool.and_self,
      w150D6Samples0044Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0044) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0044.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0044, List.all_append, Bool.and_self,
      w150D6Samples0044Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0044_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0044) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0044.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0044, List.all_append, Bool.and_self,
      w150D6Samples0044Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0045Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8300, 9576, 9612, 9648, 9668, 10796], 16⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 114769326⟩, ⟨16000126, 0⟩, ⟨115386242, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045Chunk01_first : w150D6Samples0045Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045Chunk01_second : w150D6Samples0045Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045Chunk01_third : w150D6Samples0045Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045Chunk01_fourth : w150D6Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045Chunk01_fifth : w150D6Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0045 : List (SampleRow 6) :=
  w150D6Samples0045Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045_first {row : SampleRow 6} (h : row ∈ w150D6Samples0045) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0045.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0045, List.all_append, Bool.and_self,
      w150D6Samples0045Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045_second {row : SampleRow 6} (h : row ∈ w150D6Samples0045) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0045.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0045, List.all_append, Bool.and_self,
      w150D6Samples0045Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045_third {row : SampleRow 6} (h : row ∈ w150D6Samples0045) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0045.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0045, List.all_append, Bool.and_self,
      w150D6Samples0045Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0045) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0045.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0045, List.all_append, Bool.and_self,
      w150D6Samples0045Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0045_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0045) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0045.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0045, List.all_append, Bool.and_self,
      w150D6Samples0045Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0046Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10636, 11724, 11780, 11836, 12536, 13488], 20⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 114153942⟩, ⟨18666792, 0⟩, ⟨114616584, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046Chunk01_first : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046Chunk01_second : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046Chunk01_third : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046Chunk01_fourth : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046Chunk01_fifth : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0046 : List (SampleRow 6) :=
  w150D6Samples0046Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046_first {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046_second {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046_third {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0046_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0047Chunk01 : List (SampleRow 6) := [
  ⟨⟨![15218, 16110, 16206, 16704, 17682, 18880], 28⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 113538558⟩, ⟨21333458, 0⟩, ⟨113846926, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047Chunk01_first : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047Chunk01_second : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047Chunk01_third : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047Chunk01_fourth : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047Chunk01_fifth : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0047 : List (SampleRow 6) :=
  w150D6Samples0047Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047_first {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047_second {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047_third {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0047_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0048Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8928, 8968, 9008, 9654, 10258, 10784], 16⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 114153942⟩, ⟨18666792, 0⟩, ⟨114616584, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048Chunk01_first : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048Chunk01_second : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048Chunk01_third : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048Chunk01_fourth : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048Chunk01_fifth : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0048 : List (SampleRow 6) :=
  w150D6Samples0048Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048_first {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048_second {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048_third {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0048_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0049Chunk01 : List (SampleRow 6) := [
  ⟨⟨![15438, 15930, 16328, 16601, 17623, 18880], 28⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 112923174⟩, ⟨24000124, 0⟩, ⟨113077268, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049Chunk01_first : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049Chunk01_second : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049Chunk01_third : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049Chunk01_fourth : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049Chunk01_fifth : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0049 : List (SampleRow 6) :=
  w150D6Samples0049Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049_first {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049_second {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049_third {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0049_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0050Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13653, 13829, 13917, 14056, 14769, 16176], 24⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666790, 0⟩, ⟨112307610, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050Chunk01_first : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050Chunk01_second : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050Chunk01_third : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050Chunk01_fourth : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050Chunk01_fifth : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0050 : List (SampleRow 6) :=
  w150D6Samples0050Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050_first {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050_second {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050_third {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0050_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0051Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3231, 3270, 4360, 4438, 4477, 5424], 7⟩, ⟨⟨0, 141846266⟩, ⟨0, 240000000⟩, ⟨0, 88846248⟩, ⟨164444574, 0⟩, ⟨100883692, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk01_first : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk01_second : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk01_third : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk01_fourth : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk01_fifth : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0051Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3257, 3296, 4334, 4412, 4477, 5424], 7⟩, ⟨⟨0, 141384726⟩, ⟨0, 240000000⟩, ⟨0, 78692402⟩, ⟨152444574, 0⟩, ⟨88872154, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk02_first : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk02_second : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk02_third : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk02_fourth : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk02_fifth : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0051Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3296, 3335, 4295, 4412, 4438, 5424], 7⟩, ⟨⟨0, 140923186⟩, ⟨0, 240000000⟩, ⟨0, 68538556⟩, ⟨140444574, 0⟩, ⟨76860616, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk03_first : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk03_second : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk03_third : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk03_fourth : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051Chunk03_fifth : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0051 : List (SampleRow 6) :=
  w150D6Samples0051Chunk01 ++ w150D6Samples0051Chunk02 ++ w150D6Samples0051Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051_first {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_first, w150D6Samples0051Chunk02_first, w150D6Samples0051Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051_second {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_second, w150D6Samples0051Chunk02_second, w150D6Samples0051Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051_third {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_third, w150D6Samples0051Chunk02_third, w150D6Samples0051Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_fourth, w150D6Samples0051Chunk02_fourth, w150D6Samples0051Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0051_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_fifth, w150D6Samples0051Chunk02_fifth, w150D6Samples0051Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0052Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5882, 5939, 7286, 7352, 7405, 9336], 12⟩, ⟨⟨0, 140461646⟩, ⟨0, 240000000⟩, ⟨0, 58384710⟩, ⟨128444574, 0⟩, ⟨64849078, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk01_first : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk01_second : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk01_third : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk01_fourth : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk01_fifth : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0052Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3576, 3594, 4155, 4182, 4209, 5484], 7⟩, ⟨⟨0, 140461646⟩, ⟨0, 240000000⟩, ⟨0, 56923172⟩, ⟨124666796, 0⟩, ⟨61784120, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk02_first : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk02_second : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk02_third : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk02_fourth : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk02_fifth : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0052Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2762, 2879, 3674, 3752, 3895, 4638], 6⟩, ⟨⟨0, 149230878⟩, ⟨0, 240000000⟩, ⟨0, 83307786⟩, ⟨138444576, 0⟩, ⟨92793094, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk03_first : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk03_second : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk03_third : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk03_fourth : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052Chunk03_fifth : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0052 : List (SampleRow 6) :=
  w150D6Samples0052Chunk01 ++ w150D6Samples0052Chunk02 ++ w150D6Samples0052Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052_first {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_first, w150D6Samples0052Chunk02_first, w150D6Samples0052Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052_second {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_second, w150D6Samples0052Chunk02_second, w150D6Samples0052Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052_third {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_third, w150D6Samples0052Chunk02_third, w150D6Samples0052Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_fourth, w150D6Samples0052Chunk02_fourth, w150D6Samples0052Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0052_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_fifth, w150D6Samples0052Chunk02_fifth, w150D6Samples0052Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0053Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2801, 2918, 3635, 3752, 3856, 4638], 6⟩, ⟨⟨0, 148769338⟩, ⟨0, 240000000⟩, ⟨0, 73153940⟩, ⟨126444576, 0⟩, ⟨80781556, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk01_first : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk01_second : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk01_third : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk01_fourth : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk01_fifth : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0053Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5360, 5549, 6608, 6674, 6859, 8550], 11⟩, ⟨⟨0, 148307798⟩, ⟨0, 240000000⟩, ⟨0, 63000094⟩, ⟨114444576, 0⟩, ⟨68770018, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk02_first : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk02_second : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk02_third : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk02_fourth : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk02_fifth : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0053Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3549, 3621, 4137, 4164, 4245, 5484], 7⟩, ⟨⟨0, 148307798⟩, ⟨0, 240000000⟩, ⟨0, 61538556⟩, ⟨110666798, 0⟩, ⟨65705060, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk03_first : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk03_second : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk03_third : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk03_fourth : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053Chunk03_fifth : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0053 : List (SampleRow 6) :=
  w150D6Samples0053Chunk01 ++ w150D6Samples0053Chunk02 ++ w150D6Samples0053Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053_first {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_first, w150D6Samples0053Chunk02_first, w150D6Samples0053Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053_second {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_second, w150D6Samples0053Chunk02_second, w150D6Samples0053Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053_third {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_third, w150D6Samples0053Chunk02_third, w150D6Samples0053Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_fourth, w150D6Samples0053Chunk02_fourth, w150D6Samples0053Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0053_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_fifth, w150D6Samples0053Chunk02_fifth, w150D6Samples0053Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0054Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5654, 6397, 6631, 7621, 7699, 9198], 12⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 79230862⟩, ⟨116222356, 0⟩, ⟨87767454, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk01_first : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk01_second : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk01_third : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk01_fourth : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk01_fifth : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0054Chunk02 : List (SampleRow 6) := [
  ⟨⟨![7556, 8275, 9139, 10066, 10222, 12342], 16⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 77769324⟩, ⟨112444578, 0⟩, ⟨84702496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk02_first : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk02_second : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk02_third : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk02_fourth : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054Chunk02_fifth : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0054 : List (SampleRow 6) :=
  w150D6Samples0054Chunk01 ++ w150D6Samples0054Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054_first {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_first, w150D6Samples0054Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054_second {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_second, w150D6Samples0054Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054_third {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_third, w150D6Samples0054Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_fourth, w150D6Samples0054Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0054_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_fifth, w150D6Samples0054Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0055Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5315, 5956, 5995, 6844, 6922, 8568], 11⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 76307786⟩, ⟨108666800, 0⟩, ⟨81637538, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk01_first : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk01_second : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk01_third : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk01_fourth : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk01_fifth : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0055Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4755, 5424, 5580, 6288, 6366, 7587], 10⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 69077016⟩, ⟨104222356, 0⟩, ⟨75755916, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk02_first : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk02_second : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk02_third : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk02_fourth : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055Chunk02_fifth : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0055 : List (SampleRow 6) :=
  w150D6Samples0055Chunk01 ++ w150D6Samples0055Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055_first {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_first, w150D6Samples0055Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055_second {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_second, w150D6Samples0055Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055_third {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_third, w150D6Samples0055Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_fourth, w150D6Samples0055Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0055_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_fifth, w150D6Samples0055Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0056Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8658, 9438, 10389, 11124, 11334, 13857], 18⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 67615478⟩, ⟨100444578, 0⟩, ⟨72690958, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056Chunk01_first : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056Chunk01_second : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056Chunk01_third : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056Chunk01_fourth : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056Chunk01_fifth : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0056 : List (SampleRow 6) :=
  w150D6Samples0056Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056_first {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056_second {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056_third {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0056_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0057Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8397, 9147, 9525, 10386, 10518, 13227], 17⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 66153940⟩, ⟨96666800, 0⟩, ⟨69626000, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057Chunk01_first : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057Chunk01_second : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057Chunk01_third : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057Chunk01_fourth : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057Chunk01_fifth : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0057 : List (SampleRow 6) :=
  w150D6Samples0057Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057_first {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057_second {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057_third {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0057_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0058Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6616, 8145, 8497, 8673, 8905, 9564], 14⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 76615476⟩, ⟨97777914, 0⟩, ⟨85806772, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk01_first : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk01_second : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk01_third : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk01_fourth : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk01_fifth : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0058Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2796, 3420, 3600, 3690, 3840, 4254], 6⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 75153938⟩, ⟨94000136, 0⟩, ⟨82741814, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk02_first : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk02_second : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk02_third : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk02_fourth : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058Chunk02_fifth : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0058 : List (SampleRow 6) :=
  w150D6Samples0058Chunk01 ++ w150D6Samples0058Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058_first {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_first, w150D6Samples0058Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058_second {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_second, w150D6Samples0058Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058_third {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_third, w150D6Samples0058Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_fourth, w150D6Samples0058Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0058_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_fifth, w150D6Samples0058Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
