import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data002 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0029Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8432, 9504, 10120, 10784, 18760], 16⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨615354, 0⟩, ⟨2666702, 0⟩, ⟨23231170, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029Chunk01_first : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029Chunk01_second : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029Chunk01_third : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029Chunk01_fourth : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029Chunk01_fifth : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0029 : List (SampleRow 5) :=
  w150D5Samples0029Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029_first {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029_second {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029_third {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0029_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0030Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5872, 7560, 7600, 8088, 14080], 12⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨2666702, 0⟩, ⟨30616210, 0⟩⟩⟩,
  ⟨⟨![5766, 6894, 7382, 8088, 15070], 12⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999968, 0⟩, ⟨18666702, 0⟩, ⟨26046978, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030Chunk01_first : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030Chunk01_second : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030Chunk01_third : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030Chunk01_fourth : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030Chunk01_fifth : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0030 : List (SampleRow 5) :=
  w150D5Samples0030Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030_first {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030_second {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030_third {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0030_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0031Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5056, 5252, 5644, 6744, 13304], 10⟩, ⟨⟨14615354, 0⟩, ⟨0, 0⟩, ⟨12769198, 0⟩, ⟨30666702, 0⟩, ⟨31147402, 0⟩⟩⟩,
  ⟨⟨![7710, 8376, 9556, 10784, 21174], 16⟩, ⟨⟨11999970, 0⟩, ⟨0, 0⟩, ⟨10153814, 0⟩, ⟨18666702, 0⟩, ⟨33432018, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031Chunk01_first : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031Chunk01_second : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031Chunk01_third : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031Chunk01_fourth : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031Chunk01_fifth : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0031 : List (SampleRow 5) :=
  w150D5Samples0031Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031_first {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031_second {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031_third {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0031_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0032Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6194, 6630, 7536, 8088, 14752], 12⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨3230738, 0⟩, ⟨6666702, 0⟩, ⟨20946554, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032Chunk01_first : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032Chunk01_second : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032Chunk01_third : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032Chunk01_fourth : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032Chunk01_fifth : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0032 : List (SampleRow 5) :=
  w150D5Samples0032Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032_first {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032_second {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032_third {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0032_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0033Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7954, 8946, 9982, 10784, 19934], 16⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨5384584, 0⟩, ⟨6666702, 0⟩, ⟨28331594, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033Chunk01_first : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033Chunk01_second : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033Chunk01_third : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033Chunk01_fourth : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033Chunk01_fifth : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0033 : List (SampleRow 5) :=
  w150D5Samples0033Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033_first {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033_second {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033_third {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0033_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0034Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7930, 7978, 9970, 10784, 20938], 16⟩, ⟨⟨9384586, 0⟩, ⟨0, 0⟩, ⟨7538430, 0⟩, ⟨6666702, 0⟩, ⟨35716634, 0⟩⟩⟩,
  ⟨⟨![5604, 5752, 5826, 6744, 12074], 10⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨0, 1538492⟩, ⟨0, 5333298⟩, ⟨15846130, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034Chunk01_first : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034Chunk01_second : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034Chunk01_third : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034Chunk01_fourth : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034Chunk01_fifth : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0034 : List (SampleRow 5) :=
  w150D5Samples0034Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034_first {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034_second {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034_third {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0034_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0035Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6568, 6884, 7102, 8088, 14558], 12⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨615354, 0⟩, ⟨0, 5333298⟩, ⟨23231170, 0⟩⟩⟩,
  ⟨⟨![6444, 6988, 7028, 8088, 14652], 12⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨0, 5333298⟩, ⟨30616210, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035Chunk01_first : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035Chunk01_second : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035Chunk01_third : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035Chunk01_fourth : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035Chunk01_fifth : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0035 : List (SampleRow 5) :=
  w150D5Samples0035Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035_first {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035_second {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035_third {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0035_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0036Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4464, 4484, 4504, 5392, 9956], 8⟩, ⟨⟨6769202, 0⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨0, 5333298⟩, ⟨38001250, 0⟩⟩⟩,
  ⟨⟨![6812, 7212, 8012, 9440, 18924], 14⟩, ⟨⟨0, 14000032⟩, ⟨0, 48000000⟩, ⟨0, 15846180⟩, ⟨38666702, 0⟩, ⟨31147402, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036Chunk01_first : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036Chunk01_second : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036Chunk01_third : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036Chunk01_fourth : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036Chunk01_fifth : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0036 : List (SampleRow 5) :=
  w150D5Samples0036Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036_first {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036_second {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036_third {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0036_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0037Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6772, 7166, 7954, 9440, 19068], 14⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 16461566⟩, ⟨48000036, 0⟩, ⟨34646120, 0⟩⟩⟩,
  ⟨⟨![5488, 6104, 7304, 8088, 16216], 12⟩, ⟨⟨0, 16615416⟩, ⟨0, 48000000⟩, ⟨0, 18461564⟩, ⟨26666702, 0⟩, ⟨33432018, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037Chunk01_first : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037Chunk01_second : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037Chunk01_third : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037Chunk01_fourth : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037Chunk01_fifth : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0037 : List (SampleRow 5) :=
  w150D5Samples0037Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037_first {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037_second {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037_third {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0037_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0038Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3660, 3668, 5272, 5392, 10808], 8⟩, ⟨⟨0, 19230800⟩, ⟨0, 48000000⟩, ⟨0, 21076948⟩, ⟨14666702, 0⟩, ⟨35716634, 0⟩⟩⟩,
  ⟨⟨![4812, 5002, 5382, 6744, 14060], 10⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 16461566⟩, ⟨48000036, 0⟩, ⟨34646120, 0⟩⟩⟩,
  ⟨⟨![3179, 3245, 3278, 3864, 4434], 5⟩, ⟨⟨9230730, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨32000042, 0⟩, ⟨38423064, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk01_first : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk01_second : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk01_third : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk01_fourth : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk01_fifth : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0038Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5016, 5160, 5232, 6144, 7248], 8⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨0, 21384642⟩, ⟨8000042, 0⟩, ⟨38423064, 0⟩⟩⟩,
  ⟨⟨![3118, 3196, 3235, 3852, 4599], 5⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨0, 21384642⟩, ⟨8000042, 0⟩, ⟨38423064, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk02_first : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk02_second : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk02_third : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk02_fourth : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038Chunk02_fifth : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0038 : List (SampleRow 5) :=
  w150D5Samples0038Chunk01 ++ w150D5Samples0038Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038_first {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_first, w150D5Samples0038Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038_second {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_second, w150D5Samples0038Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038_third {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_third, w150D5Samples0038Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_fourth, w150D5Samples0038Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0038_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_fifth, w150D5Samples0038Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0039Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3066, 3144, 3261, 3852, 4677], 5⟩, ⟨⟨4615354, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨5333376, 0⟩, ⟨26384602, 0⟩⟩⟩,
  ⟨⟨![4599, 5046, 5202, 6132, 7821], 8⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666710, 0⟩, ⟨14346140, 0⟩⟩⟩,
  ⟨⟨![8492, 8751, 9032, 10188, 13937], 14⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨44, 0⟩, ⟨2307678, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk01_first : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk01_second : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk01_third : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk01_fourth : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk01_fifth : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0039Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2319, 3144, 3222, 3852, 5463], 5⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨461514, 0⟩, ⟨14666708, 0⟩, ⟨19529900, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk02_first : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk02_second : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk02_third : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk02_fourth : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039Chunk02_fifth : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0039 : List (SampleRow 5) :=
  w150D5Samples0039Chunk01 ++ w150D5Samples0039Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039_first {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_first, w150D5Samples0039Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039_second {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_second, w150D5Samples0039Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039_third {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_third, w150D5Samples0039Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_fourth, w150D5Samples0039Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0039_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_fifth, w150D5Samples0039Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0040Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2397, 3066, 3144, 3852, 5541], 5⟩, ⟨⟨4615354, 0⟩, ⟨0, 0⟩, ⟨9999976, 0⟩, ⟨12000042, 0⟩, ⟨7491438, 0⟩⟩⟩,
  ⟨⟨![2397, 3105, 3261, 3852, 5385], 5⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨461514, 0⟩, ⟨10000042, 0⟩, ⟨20245712, 0⟩⟩⟩,
  ⟨⟨![4668, 5220, 5745, 6918, 9849], 9⟩, ⟨⟨1999970, 0⟩, ⟨0, 0⟩, ⟨9999976, 0⟩, ⟨7333376, 0⟩, ⟨8207250, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk01_first : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk01_second : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk01_third : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk01_fourth : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk01_fifth : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0040Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2634, 3183, 3261, 3774, 5148], 5⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666710, 0⟩, ⟨14346140, 0⟩⟩⟩,
  ⟨⟨![4017, 5046, 5202, 6132, 8403], 8⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨461514, 0⟩, ⟨5333376, 0⟩, ⟨20961524, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk02_first : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk02_second : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk02_third : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk02_fourth : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040Chunk02_fifth : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0040 : List (SampleRow 5) :=
  w150D5Samples0040Chunk01 ++ w150D5Samples0040Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040_first {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_first, w150D5Samples0040Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040_second {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_second, w150D5Samples0040Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040_third {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_third, w150D5Samples0040Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_fourth, w150D5Samples0040Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0040_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_fifth, w150D5Samples0040Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0041Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10969, 11760, 12139, 13372, 20160], 19⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨44, 0⟩, ⟨2307678, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041Chunk01_first : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041Chunk01_second : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041Chunk01_third : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041Chunk01_fourth : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041Chunk01_fifth : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0041 : List (SampleRow 5) :=
  w150D5Samples0041Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041_first {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041_second {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041_third {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0041_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0042Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8675, 9548, 10112, 12036, 17229], 16⟩, ⟨⟨0, 615414⟩, ⟨0, 0⟩, ⟨9999976, 0⟩, ⟨2666710, 0⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![3816, 4860, 5028, 6120, 8976], 8⟩, ⟨⟨2076890, 0⟩, ⟨0, 0⟩, ⟨7461514, 0⟩, ⟨12000042, 0⟩, ⟨7491438, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042Chunk01_first : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042Chunk01_second : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042Chunk01_third : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042Chunk01_fourth : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042Chunk01_fifth : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0042 : List (SampleRow 5) :=
  w150D5Samples0042Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042_first {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042_second {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042_third {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0042_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0043Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6168, 6888, 7584, 9096, 13464], 12⟩, ⟨⟨0, 538494⟩, ⟨0, 0⟩, ⟨7461514, 0⟩, ⟨7333376, 0⟩, ⟨8207250, 0⟩⟩⟩,
  ⟨⟨![6170, 6702, 6968, 7460, 12300], 11⟩, ⟨⟨0, 3153878⟩, ⟨0, 0⟩, ⟨8692282, 0⟩, ⟨44, 0⟩, ⟨2307678, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043Chunk01_first : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043Chunk01_second : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043Chunk01_third : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043Chunk01_fourth : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043Chunk01_fifth : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0043 : List (SampleRow 5) :=
  w150D5Samples0043Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043_first {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043_second {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043_third {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0043_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0044Chunk01 : List (SampleRow 5) := [
  ⟨⟨![11492, 12516, 13028, 14984, 23580], 21⟩, ⟨⟨0, 3153878⟩, ⟨0, 0⟩, ⟨7461514, 0⟩, ⟨2666710, 0⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![4180, 4258, 4621, 6210, 9531], 8⟩, ⟨⟨2615354, 0⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨16666708, 0⟩, ⟨6775626, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044Chunk01_first : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044Chunk01_second : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044Chunk01_third : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044Chunk01_fourth : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044Chunk01_fifth : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0044 : List (SampleRow 5) :=
  w150D5Samples0044Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044_first {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044_second {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044_third {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0044_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0045Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2526, 2544, 3027, 3912, 5991], 5⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨23111152, 0⟩, ⟨16455966, 0⟩⟩⟩,
  ⟨⟨![7845, 9183, 9687, 12162, 18723], 16⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨12000042, 0⟩, ⟨7491438, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045Chunk01_first : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045Chunk01_second : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045Chunk01_third : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045Chunk01_fourth : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045Chunk01_fifth : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0045 : List (SampleRow 5) :=
  w150D5Samples0045Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045_first {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045_second {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045_third {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0045_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0046Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5271, 6111, 6867, 8280, 13071], 11⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨18444486, 0⟩, ⟨17171778, 0⟩⟩⟩,
  ⟨⟨![3760, 4970, 5082, 5500, 9488], 8⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨24888930, 0⟩, ⟨26852118, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046Chunk01_first : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046Chunk01_second : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046Chunk01_third : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046Chunk01_fourth : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046Chunk01_fifth : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0046 : List (SampleRow 5) :=
  w150D5Samples0046Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046_first {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046_second {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046_third {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0046_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0047Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8277, 9009, 9945, 11910, 18459], 16⟩, ⟨⟨0, 2615414⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨7333376, 0⟩, ⟨8207250, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047Chunk01_first : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047Chunk01_second : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047Chunk01_third : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047Chunk01_fourth : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047Chunk01_fifth : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0047 : List (SampleRow 5) :=
  w150D5Samples0047Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047_first {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047_second {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047_third {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0047_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0048Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9053, 10037, 11503, 12960, 21247], 18⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨13777820, 0⟩, ⟨17887590, 0⟩⟩⟩,
  ⟨⟨![4292, 5588, 5776, 6108, 10636], 9⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨20222264, 0⟩, ⟨27567930, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048Chunk01_first : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048Chunk01_second : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048Chunk01_third : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048Chunk01_fourth : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048Chunk01_fifth : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0048 : List (SampleRow 5) :=
  w150D5Samples0048Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048_first {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048_second {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048_third {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0048_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0049Chunk01 : List (SampleRow 5) := [
  ⟨⟨![12560, 13532, 14018, 16110, 26580], 23⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨2666710, 0⟩, ⟨8923062, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049Chunk01_first : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049Chunk01_second : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049Chunk01_third : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049Chunk01_fourth : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049Chunk01_fifth : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0049 : List (SampleRow 5) :=
  w150D5Samples0049Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049_first {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049_second {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049_third {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0049_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0050Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6296, 7128, 7576, 8144, 14056], 12⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨9111154, 0⟩, ⟨18603402, 0⟩⟩⟩,
  ⟨⟨![3904, 5040, 5056, 5424, 9376], 8⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨15555598, 0⟩, ⟨28283742, 0⟩⟩⟩,
  ⟨⟨![5684, 5864, 6176, 8432, 13444], 11⟩, ⟨⟨2615354, 0⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨8666708, 0⟩, ⟨6775626, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050Chunk01_first : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050Chunk01_second : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050Chunk01_third : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050Chunk01_fourth : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050Chunk01_fifth : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0050 : List (SampleRow 5) :=
  w150D5Samples0050Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050_first {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050_second {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050_third {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0050_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0051Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2518, 2620, 2671, 3896, 6295], 5⟩, ⟨⟨0, 12000032⟩, ⟨0, 16000000⟩, ⟨0, 4769256⟩, ⟨24666708, 0⟩, ⟨9235882, 0⟩⟩⟩,
  ⟨⟨![4976, 5096, 5936, 7604, 12388], 10⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨15111152, 0⟩, ⟨16455966, 0⟩⟩⟩,
  ⟨⟨![3362, 3464, 4025, 5366, 8983], 7⟩, ⟨⟨0, 8000032⟩, ⟨0, 16000000⟩, ⟨0, 3461564⟩, ⟨31111152, 0⟩, ⟨18916222, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk01_first : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk01_second : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk01_third : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk01_fourth : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk01_fifth : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0051Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2450, 2654, 2858, 3590, 6448], 5⟩, ⟨⟨10615354, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨21555596, 0⟩, ⟨26136306, 0⟩⟩⟩,
  ⟨⟨![3311, 3566, 3872, 5264, 9187], 7⟩, ⟨⟨0, 4000032⟩, ⟨0, 16000000⟩, ⟨0, 2153872⟩, ⟨37555596, 0⟩, ⟨28596562, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk02_first : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk02_second : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk02_third : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk02_fourth : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051Chunk02_fifth : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0051 : List (SampleRow 5) :=
  w150D5Samples0051Chunk01 ++ w150D5Samples0051Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051_first {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_first, w150D5Samples0051Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051_second {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_second, w150D5Samples0051Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051_third {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_third, w150D5Samples0051Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_fourth, w150D5Samples0051Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0051_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_fifth, w150D5Samples0051Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0052Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4968, 5601, 5811, 7536, 12084], 10⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨4000042, 0⟩, ⟨7491438, 0⟩⟩⟩,
  ⟨⟨![5778, 6414, 7374, 8964, 14670], 12⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨10444486, 0⟩, ⟨17171778, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052Chunk01_first : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052Chunk01_second : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052Chunk01_third : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052Chunk01_fourth : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052Chunk01_fifth : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0052 : List (SampleRow 5) :=
  w150D5Samples0052Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052_first {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052_second {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052_third {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0052_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0053Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6240, 7368, 7880, 9006, 16306], 13⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨16888930, 0⟩, ⟨26852118, 0⟩⟩⟩,
  ⟨⟨![6478, 6782, 7390, 8894, 17256], 13⟩, ⟨⟨14615354, 0⟩, ⟨0, 0⟩, ⟨9307666, 0⟩, ⟨28000040, 0⟩, ⟨35816646, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053Chunk01_first : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053Chunk01_second : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053Chunk01_third : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053Chunk01_fourth : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053Chunk01_fifth : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0053 : List (SampleRow 5) :=
  w150D5Samples0053Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053_first {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053_second {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053_third {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0053_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0054Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5691, 5994, 6600, 8870, 16045], 12⟩, ⟨⟨0, 32⟩, ⟨0, 16000000⟩, ⟨0, 846180⟩, ⟨44000040, 0⟩, ⟨38276902, 0⟩⟩⟩,
  ⟨⟨![6234, 6765, 7771, 8816, 17214], 13⟩, ⟨⟨11999970, 0⟩, ⟨0, 0⟩, ⟨9307666, 0⟩, ⟨23333374, 0⟩, ⟨36532458, 0⟩⟩⟩,
  ⟨⟨![2706, 2790, 2916, 3546, 6042], 5⟩, ⟨⟨0, 2615414⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨0, 666624⟩, ⟨8207250, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054Chunk01_first : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054Chunk01_second : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054Chunk01_third : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054Chunk01_fourth : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054Chunk01_fifth : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0054 : List (SampleRow 5) :=
  w150D5Samples0054Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054_first {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054_second {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054_third {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0054_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0055Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8039, 8529, 10038, 11388, 19606], 16⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨5777820, 0⟩, ⟨17887590, 0⟩⟩⟩,
  ⟨⟨![5962, 6678, 7462, 8144, 14954], 12⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨12222264, 0⟩, ⟨27567930, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055Chunk01_first : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055Chunk01_second : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055Chunk01_third : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055Chunk01_fourth : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055Chunk01_fifth : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0055 : List (SampleRow 5) :=
  w150D5Samples0055Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055_first {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055_second {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055_third {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0055_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0056Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5431, 5449, 6862, 7454, 14404], 11⟩, ⟨⟨9384586, 0⟩, ⟨0, 0⟩, ⟨9307666, 0⟩, ⟨18666708, 0⟩, ⟨37248270, 0⟩⟩⟩,
  ⟨⟨![5562, 5722, 5802, 6834, 12080], 10⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨0, 5333290⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![4912, 5156, 5302, 6108, 10922], 9⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨1111154, 0⟩, ⟨18603402, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056Chunk01_first : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056Chunk01_second : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056Chunk01_third : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056Chunk01_fourth : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056Chunk01_fifth : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0056 : List (SampleRow 5) :=
  w150D5Samples0056Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056_first {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056_second {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056_third {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0056_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0057Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4296, 4648, 4664, 5424, 9768], 8⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨7555598, 0⟩, ⟨28283742, 0⟩⟩⟩,
  ⟨⟨![2790, 2798, 2806, 3388, 6218], 5⟩, ⟨⟨6769202, 0⟩, ⟨0, 0⟩, ⟨9307666, 0⟩, ⟨14000042, 0⟩, ⟨37964082, 0⟩⟩⟩,
  ⟨⟨![5362, 5666, 6274, 7442, 14856], 11⟩, ⟨⟨0, 14000032⟩, ⟨0, 48000000⟩, ⟨0, 19307712⟩, ⟨36000040, 0⟩, ⟨35816646, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057Chunk01_first : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057Chunk01_second : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057Chunk01_third : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057Chunk01_fourth : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057Chunk01_fifth : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0057 : List (SampleRow 5) :=
  w150D5Samples0057Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057_first {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057_second {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057_third {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0057_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0058Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8134, 8519, 9289, 12158, 23100], 17⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 19923098⟩, ⟨48000040, 0⟩, ⟨38276902, 0⟩⟩⟩,
  ⟨⟨![3652, 4061, 4871, 5412, 10804], 8⟩, ⟨⟨0, 16615416⟩, ⟨0, 48000000⟩, ⟨0, 19307712⟩, ⟨31333374, 0⟩, ⟨36532458, 0⟩⟩⟩,
  ⟨⟨![2283, 2285, 3298, 3382, 6752], 5⟩, ⟨⟨0, 19230800⟩, ⟨0, 48000000⟩, ⟨0, 19307712⟩, ⟨26666708, 0⟩, ⟨37248270, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058Chunk01_first : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058Chunk01_second : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058Chunk01_third : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058Chunk01_fourth : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058Chunk01_fifth : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0058 : List (SampleRow 5) :=
  w150D5Samples0058Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058_first {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058_second {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058_third {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0058_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0059Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4774, 4907, 5173, 7200, 13946], 10⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 19923098⟩, ⟨48000040, 0⟩, ⟨38276902, 0⟩⟩⟩,
  ⟨⟨![4829, 5075, 5198, 6654, 7044], 8⟩, ⟨⟨9230730, 0⟩, ⟨0, 0⟩, ⟨0, 21384654⟩, ⟨48000036, 0⟩, ⟨30961524, 0⟩⟩⟩,
  ⟨⟨![6996, 7500, 7752, 10080, 10872], 12⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨24000036, 0⟩, ⟨30961524, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059Chunk01_first : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059Chunk01_second : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059Chunk01_third : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059Chunk01_fourth : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059Chunk01_fifth : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0059 : List (SampleRow 5) :=
  w150D5Samples0059Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059_first {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059_second {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059_third {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0059_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0060Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4928, 5480, 5756, 8064, 8172], 9⟩, ⟨⟨13230738, 0⟩, ⟨0, 0⟩, ⟨0, 18615416⟩, ⟨26666702, 0⟩, ⟨37576908, 0⟩⟩⟩,
  ⟨⟨![2370, 3075, 3165, 4410, 4980], 5⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨5076892, 0⟩, ⟨20000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![3123, 3393, 3870, 5310, 5904], 6⟩, ⟨⟨11230738, 0⟩, ⟨0, 0⟩, ⟨0, 6769262⟩, ⟨23333368, 0⟩, ⟨26423062, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk01_first : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk01_second : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk01_third : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk01_fourth : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk01_fifth : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0060Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3966, 4782, 5100, 7020, 7932], 8⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨15333368, 0⟩, ⟨16871780, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk02_first : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk02_second : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk02_third : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk02_fourth : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060Chunk02_fifth : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0060 : List (SampleRow 5) :=
  w150D5Samples0060Chunk01 ++ w150D5Samples0060Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060_first {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_first, w150D5Samples0060Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060_second {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_second, w150D5Samples0060Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060_third {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_third, w150D5Samples0060Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_fourth, w150D5Samples0060Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0060_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_fifth, w150D5Samples0060Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
