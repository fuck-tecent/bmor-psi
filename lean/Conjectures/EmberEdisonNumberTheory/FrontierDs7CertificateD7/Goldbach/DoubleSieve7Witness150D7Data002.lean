import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D7Data002 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0027Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8582, 8633, 9126, 9228, 9398, 9823, 10010], 18⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027Chunk01_first : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027Chunk01_second : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027Chunk01_third : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027Chunk01_fourth : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027Chunk01_fifth : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0027 : List (SampleRow 7) :=
  w150D7Samples0027Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027_first {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027_second {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027_third {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0027_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0028Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6639, 6690, 7132, 7234, 7285, 7676, 7744], 14⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028Chunk01_first : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028Chunk01_second : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028Chunk01_third : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028Chunk01_fourth : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028Chunk01_fifth : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0028 : List (SampleRow 7) :=
  w150D7Samples0028Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028_first {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028_second {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028_third {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0028_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0029Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14986, 15241, 15360, 15598, 16159, 16720, 17536], 31⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029Chunk01_first : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029Chunk01_second : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029Chunk01_third : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029Chunk01_fourth : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029Chunk01_fifth : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0029 : List (SampleRow 7) :=
  w150D7Samples0029Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029_first {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029_second {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029_third {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0029_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0030Chunk01 : List (SampleRow 7) := [
  ⟨⟨![12451, 12706, 12825, 13165, 13726, 14083, 14644], 26⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030Chunk01_first : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030Chunk01_second : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030Chunk01_third : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030Chunk01_fourth : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030Chunk01_fifth : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0030 : List (SampleRow 7) :=
  w150D7Samples0030Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030_first {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030_second {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030_third {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0030_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0031Chunk01 : List (SampleRow 7) := [
  ⟨⟨![9021, 9276, 9446, 9548, 10160, 10313, 10636], 19⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031Chunk01_first : w150D7Samples0031Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031Chunk01_second : w150D7Samples0031Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031Chunk01_third : w150D7Samples0031Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031Chunk01_fourth : w150D7Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031Chunk01_fifth : w150D7Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0031 : List (SampleRow 7) :=
  w150D7Samples0031Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031_first {row : SampleRow 7} (h : row ∈ w150D7Samples0031) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0031.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0031, List.all_append, Bool.and_self,
      w150D7Samples0031Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031_second {row : SampleRow 7} (h : row ∈ w150D7Samples0031) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0031.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0031, List.all_append, Bool.and_self,
      w150D7Samples0031Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031_third {row : SampleRow 7} (h : row ∈ w150D7Samples0031) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0031.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0031, List.all_append, Bool.and_self,
      w150D7Samples0031Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0031) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0031.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0031, List.all_append, Bool.and_self,
      w150D7Samples0031Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0031_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0031) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0031.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0031, List.all_append, Bool.and_self,
      w150D7Samples0031Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0032Chunk01 : List (SampleRow 7) := [
  ⟨⟨![12468, 12723, 12910, 13148, 13471, 13998, 14882], 26⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032Chunk01_first : w150D7Samples0032Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032Chunk01_second : w150D7Samples0032Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032Chunk01_third : w150D7Samples0032Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032Chunk01_fourth : w150D7Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032Chunk01_fifth : w150D7Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0032 : List (SampleRow 7) :=
  w150D7Samples0032Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032_first {row : SampleRow 7} (h : row ∈ w150D7Samples0032) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0032.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0032, List.all_append, Bool.and_self,
      w150D7Samples0032Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032_second {row : SampleRow 7} (h : row ∈ w150D7Samples0032) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0032.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0032, List.all_append, Bool.and_self,
      w150D7Samples0032Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032_third {row : SampleRow 7} (h : row ∈ w150D7Samples0032) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0032.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0032, List.all_append, Bool.and_self,
      w150D7Samples0032Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0032) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0032.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0032, List.all_append, Bool.and_self,
      w150D7Samples0032Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0032_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0032) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0032.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0032, List.all_append, Bool.and_self,
      w150D7Samples0032Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0033Chunk01 : List (SampleRow 7) := [
  ⟨⟨![9933, 10188, 10375, 10715, 11038, 11361, 11990], 21⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033Chunk01_first : w150D7Samples0033Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033Chunk01_second : w150D7Samples0033Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033Chunk01_third : w150D7Samples0033Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033Chunk01_fourth : w150D7Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033Chunk01_fifth : w150D7Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0033 : List (SampleRow 7) :=
  w150D7Samples0033Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033_first {row : SampleRow 7} (h : row ∈ w150D7Samples0033) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0033.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0033, List.all_append, Bool.and_self,
      w150D7Samples0033Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033_second {row : SampleRow 7} (h : row ∈ w150D7Samples0033) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0033.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0033, List.all_append, Bool.and_self,
      w150D7Samples0033Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033_third {row : SampleRow 7} (h : row ∈ w150D7Samples0033) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0033.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0033, List.all_append, Bool.and_self,
      w150D7Samples0033Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0033) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0033.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0033, List.all_append, Bool.and_self,
      w150D7Samples0033Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0033_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0033) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0033.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0033, List.all_append, Bool.and_self,
      w150D7Samples0033Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0034Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6503, 6758, 6996, 7098, 7472, 7591, 7982], 14⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk01_first : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk01_second : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk01_third : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk01_fourth : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk01_fifth : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0034Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7078, 7367, 7418, 7520, 8081, 8166, 8370], 15⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk02_first : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk02_second : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk02_third : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk02_fourth : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034Chunk02_fifth : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0034 : List (SampleRow 7) :=
  w150D7Samples0034Chunk01 ++ w150D7Samples0034Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034_first {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_first, w150D7Samples0034Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034_second {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_second, w150D7Samples0034Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034_third {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_third, w150D7Samples0034Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_fourth, w150D7Samples0034Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0034_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_fifth, w150D7Samples0034Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0035Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10525, 10814, 10882, 11154, 11358, 11817, 12650], 22⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035Chunk01_first : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035Chunk01_second : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035Chunk01_third : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035Chunk01_fourth : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035Chunk01_fifth : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0035 : List (SampleRow 7) :=
  w150D7Samples0035Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035_first {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035_second {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035_third {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0035_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0036Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7990, 8279, 8347, 8721, 8925, 9180, 9758], 17⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk01_first : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk01_second : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk01_third : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk01_fourth : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk01_fifth : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0036Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7095, 7435, 7503, 7537, 7741, 7996, 8693], 15⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk02_first : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk02_second : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk02_third : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk02_fourth : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036Chunk02_fifth : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0036 : List (SampleRow 7) :=
  w150D7Samples0036Chunk01 ++ w150D7Samples0036Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036_first {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_first, w150D7Samples0036Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036_second {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_second, w150D7Samples0036Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036_third {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_third, w150D7Samples0036Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_fourth, w150D7Samples0036Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0036_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_fifth, w150D7Samples0036Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0037Chunk01 : List (SampleRow 7) := [
  ⟨⟨![21761, 21965, 22186, 22475, 23733, 24243, 25637], 45⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037Chunk01_first : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037Chunk01_second : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037Chunk01_third : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037Chunk01_fourth : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037Chunk01_fifth : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0037 : List (SampleRow 7) :=
  w150D7Samples0037Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037_first {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037_second {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037_third {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0037_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0038Chunk01 : List (SampleRow 7) := [
  ⟨⟨![18736, 18940, 19161, 19552, 20776, 21082, 22153], 39⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038Chunk01_first : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038Chunk01_second : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038Chunk01_third : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038Chunk01_fourth : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038Chunk01_fifth : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0038 : List (SampleRow 7) :=
  w150D7Samples0038Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038_first {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038_second {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038_third {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0038_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0039Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14343, 14547, 14819, 14921, 16145, 16247, 16978], 30⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039Chunk01_first : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039Chunk01_second : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039Chunk01_third : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039Chunk01_fourth : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039Chunk01_fifth : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0039 : List (SampleRow 7) :=
  w150D7Samples0039Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039_first {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039_second {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039_third {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0039_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0040Chunk01 : List (SampleRow 7) := [
  ⟨⟨![15847, 16051, 16340, 16629, 17241, 17717, 18975], 33⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040Chunk01_first : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040Chunk01_second : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040Chunk01_third : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040Chunk01_fourth : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040Chunk01_fifth : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0040 : List (SampleRow 7) :=
  w150D7Samples0040Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040_first {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040_second {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040_third {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0040_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0041Chunk01 : List (SampleRow 7) := [
  ⟨⟨![12822, 13026, 13315, 13706, 14284, 14556, 15491], 27⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041Chunk01_first : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041Chunk01_second : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041Chunk01_third : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041Chunk01_fourth : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041Chunk01_fifth : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0041 : List (SampleRow 7) :=
  w150D7Samples0041Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041_first {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041_second {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041_third {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0041_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0042Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8429, 8633, 8973, 9075, 9653, 9721, 10316], 18⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk01_first : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk01_second : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk01_third : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk01_fourth : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk01_fifth : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0042Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10018, 10256, 10307, 10409, 11378, 11412, 11820], 21⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk02_first : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk02_second : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk02_third : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk02_fourth : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042Chunk02_fifth : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0042 : List (SampleRow 7) :=
  w150D7Samples0042Chunk01 ++ w150D7Samples0042Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042_first {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_first, w150D7Samples0042Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042_second {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_second, w150D7Samples0042Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042_third {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_third, w150D7Samples0042Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_fourth, w150D7Samples0042Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0042_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_fifth, w150D7Samples0042Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0043Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11522, 11760, 11828, 12151, 12440, 12848, 13851], 24⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043Chunk01_first : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043Chunk01_second : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043Chunk01_third : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043Chunk01_fourth : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043Chunk01_fifth : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0043 : List (SampleRow 7) :=
  w150D7Samples0043Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043_first {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043_second {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043_third {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0043_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0044Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8497, 8735, 8803, 9228, 9483, 9687, 10367], 18⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk01_first : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk01_second : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk01_third : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk01_fourth : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk01_fifth : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0044Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7129, 7418, 7486, 7520, 7758, 7962, 8727], 15⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk02_first : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk02_second : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk02_third : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk02_fourth : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044Chunk02_fifth : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0044 : List (SampleRow 7) :=
  w150D7Samples0044Chunk01 ++ w150D7Samples0044Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044_first {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_first, w150D7Samples0044Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044_second {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_second, w150D7Samples0044Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044_third {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_third, w150D7Samples0044Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_fourth, w150D7Samples0044Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0044_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_fifth, w150D7Samples0044Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0045Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8701, 8735, 8786, 8888, 9806, 9840, 10044], 18⟩, ⟨⟨0, 254692632⟩, ⟨0, 336000000⟩, ⟨0, 85487432⟩, ⟨736666980, 0⟩, ⟨181074144, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045Chunk01_first : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045Chunk01_second : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045Chunk01_third : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045Chunk01_fourth : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045Chunk01_fifth : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0045 : List (SampleRow 7) :=
  w150D7Samples0045Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045_first {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045_second {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045_third {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0045_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0046Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14074, 14108, 14176, 14839, 14924, 15332, 16947], 29⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046Chunk01_first : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046Chunk01_second : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046Chunk01_third : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046Chunk01_fourth : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046Chunk01_fifth : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0046 : List (SampleRow 7) :=
  w150D7Samples0046Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046_first {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046_second {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046_third {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0046_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0047Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7653, 7687, 7755, 8316, 8367, 8571, 9251], 16⟩, ⟨⟨0, 254692632⟩, ⟨0, 336000000⟩, ⟨0, 85487432⟩, ⟨736666980, 0⟩, ⟨181074144, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk01_first : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk01_second : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk01_third : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk01_fourth : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk01_fifth : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0047Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8245, 8330, 8398, 8636, 8670, 8874, 10047], 17⟩, ⟨⟨0, 254692632⟩, ⟨0, 336000000⟩, ⟨0, 85487432⟩, ⟨736666980, 0⟩, ⟨181074144, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk02_first : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk02_second : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk02_third : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk02_fourth : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047Chunk02_fifth : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0047 : List (SampleRow 7) :=
  w150D7Samples0047Chunk01 ++ w150D7Samples0047Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047_first {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_first, w150D7Samples0047Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047_second {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_second, w150D7Samples0047Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047_third {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_third, w150D7Samples0047Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_fourth, w150D7Samples0047Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0047_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_fifth, w150D7Samples0047Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0048Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8752, 8803, 8922, 9126, 9160, 9364, 10673], 18⟩, ⟨⟨0, 229846478⟩, ⟨0, 288000000⟩, ⟨0, 58513072⟩, ⟨723333646, 0⟩, ⟨158280556, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk01_first : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk01_second : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk01_third : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk01_fourth : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk01_fifth : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0048Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10780, 10831, 10882, 11086, 11120, 11324, 13177], 22⟩, ⟨⟨0, 205000324⟩, ⟨0, 240000000⟩, ⟨0, 31538712⟩, ⟨710000312, 0⟩, ⟨135486968, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk02_first : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk02_second : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk02_third : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk02_fourth : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048Chunk02_fifth : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0048 : List (SampleRow 7) :=
  w150D7Samples0048Chunk01 ++ w150D7Samples0048Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048_first {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_first, w150D7Samples0048Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048_second {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_second, w150D7Samples0048Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048_third {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_third, w150D7Samples0048Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_fourth, w150D7Samples0048Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0048_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_fifth, w150D7Samples0048Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0049Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7823, 7874, 7925, 7942, 7976, 8928, 9132], 16⟩, ⟨⟨0, 466538784⟩, ⟨0, 720000000⟩, ⟨0, 312820772⟩, ⟨820000322, 0⟩, ⟨371435668, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk01_first : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk01_second : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk01_third : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk01_fourth : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk01_fifth : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0049Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8735, 8786, 8837, 9058, 9092, 9942, 10350], 18⟩, ⟨⟨0, 441692630⟩, ⟨0, 672000000⟩, ⟨0, 285846412⟩, ⟨806666988, 0⟩, ⟨348642080, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk02_first : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk02_second : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk02_third : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk02_fourth : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049Chunk02_fifth : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0049 : List (SampleRow 7) :=
  w150D7Samples0049Chunk01 ++ w150D7Samples0049Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049_first {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_first, w150D7Samples0049Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049_second {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_second, w150D7Samples0049Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049_third {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_third, w150D7Samples0049Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_fourth, w150D7Samples0049Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0049_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_fifth, w150D7Samples0049Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0050Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6707, 6758, 6809, 7132, 7166, 7812, 8016], 14⟩, ⟨⟨0, 416846476⟩, ⟨0, 624000000⟩, ⟨0, 258872052⟩, ⟨793333654, 0⟩, ⟨325848492, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk01_first : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk01_second : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk01_third : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk01_fourth : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk01_fifth : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0050Chunk02 : List (SampleRow 7) := [
  ⟨⟨![9681, 9732, 9851, 10055, 10157, 11024, 11500], 20⟩, ⟨⟨0, 416846476⟩, ⟨0, 624000000⟩, ⟨0, 258872052⟩, ⟨793333654, 0⟩, ⟨325848492, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk02_first : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk02_second : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk02_third : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk02_fourth : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050Chunk02_fifth : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0050 : List (SampleRow 7) :=
  w150D7Samples0050Chunk01 ++ w150D7Samples0050Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050_first {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_first, w150D7Samples0050Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050_second {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_second, w150D7Samples0050Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050_third {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_third, w150D7Samples0050Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_fourth, w150D7Samples0050Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0050_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_fifth, w150D7Samples0050Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0051Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7653, 7704, 7823, 8129, 8231, 8894, 9166], 16⟩, ⟨⟨0, 392000322⟩, ⟨0, 576000000⟩, ⟨0, 231897692⟩, ⟨780000320, 0⟩, ⟨303054904, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk01_first : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk01_second : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk01_third : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk01_fourth : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk01_fifth : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0051Chunk02 : List (SampleRow 7) := [
  ⟨⟨![4713, 4764, 4934, 5036, 5189, 5648, 5716], 10⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk02_first : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk02_second : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk02_third : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk02_fourth : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051Chunk02_fifth : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0051 : List (SampleRow 7) :=
  w150D7Samples0051Chunk01 ++ w150D7Samples0051Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051_first {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_first, w150D7Samples0051Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051_second {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_second, w150D7Samples0051Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051_third {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_third, w150D7Samples0051Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_fourth, w150D7Samples0051Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0051_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_fifth, w150D7Samples0051Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0052Chunk01 : List (SampleRow 7) := [
  ⟨⟨![9647, 9698, 9885, 10089, 10157, 10990, 11534], 20⟩, ⟨⟨0, 392000322⟩, ⟨0, 576000000⟩, ⟨0, 231897692⟩, ⟨780000320, 0⟩, ⟨303054904, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk01_first : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk01_second : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk01_third : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk01_fourth : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk01_fifth : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0052Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7619, 7670, 7857, 8163, 8231, 8860, 9200], 16⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk02_first : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk02_second : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk02_third : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk02_fourth : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052Chunk02_fifth : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0052 : List (SampleRow 7) :=
  w150D7Samples0052Chunk01 ++ w150D7Samples0052Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052_first {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_first, w150D7Samples0052Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052_second {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_second, w150D7Samples0052Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052_third {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_third, w150D7Samples0052Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_fourth, w150D7Samples0052Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0052_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_fifth, w150D7Samples0052Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0053Chunk01 : List (SampleRow 7) := [
  ⟨⟨![4679, 4730, 4968, 5070, 5189, 5614, 5750], 10⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk01_first : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk01_second : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk01_third : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk01_fourth : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk01_fifth : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0053Chunk02 : List (SampleRow 7) := [
  ⟨⟨![3699, 3750, 3988, 4090, 4141, 4532, 4600], 8⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk02_first : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk02_second : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk02_third : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk02_fourth : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053Chunk02_fifth : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0053 : List (SampleRow 7) :=
  w150D7Samples0053Chunk01 ++ w150D7Samples0053Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053_first {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_first, w150D7Samples0053Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053_second {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_second, w150D7Samples0053Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053_third {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_third, w150D7Samples0053Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_fourth, w150D7Samples0053Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0053_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_fifth, w150D7Samples0053Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0054Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10998, 11253, 11321, 11525, 11831, 12596, 13276], 23⟩, ⟨⟨0, 392000322⟩, ⟨0, 576000000⟩, ⟨0, 231897692⟩, ⟨780000320, 0⟩, ⟨303054904, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk01_first : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk01_second : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk01_third : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk01_fourth : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk01_fifth : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0054Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8970, 9225, 9293, 9599, 9905, 10466, 10942], 19⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk02_first : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk02_second : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk02_third : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk02_fourth : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054Chunk02_fifth : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0054 : List (SampleRow 7) :=
  w150D7Samples0054Chunk01 ++ w150D7Samples0054Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054_first {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_first, w150D7Samples0054Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054_second {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_second, w150D7Samples0054Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054_third {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_third, w150D7Samples0054Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_fourth, w150D7Samples0054Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0054_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_fifth, w150D7Samples0054Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0055Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6030, 6285, 6404, 6506, 6863, 7220, 7492], 13⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk01_first : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk01_second : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk01_third : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk01_fourth : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk01_fifth : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0055Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10964, 11219, 11355, 11559, 11831, 12562, 13310], 23⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk02_first : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk02_second : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk02_third : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk02_fourth : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055Chunk02_fifth : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0055 : List (SampleRow 7) :=
  w150D7Samples0055Chunk01 ++ w150D7Samples0055Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055_first {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_first, w150D7Samples0055Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055_second {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_second, w150D7Samples0055Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055_third {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_third, w150D7Samples0055Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_fourth, w150D7Samples0055Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0055_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_fifth, w150D7Samples0055Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0056Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8936, 9191, 9327, 9633, 9905, 10432, 10976], 19⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk01_first : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk01_second : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk01_third : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk01_fourth : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk01_fifth : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0056Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5996, 6251, 6438, 6540, 6863, 7186, 7526], 13⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk02_first : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk02_second : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk02_third : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk02_fourth : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056Chunk02_fifth : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0056 : List (SampleRow 7) :=
  w150D7Samples0056Chunk01 ++ w150D7Samples0056Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056_first {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_first, w150D7Samples0056Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056_second {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_second, w150D7Samples0056Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056_third {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_third, w150D7Samples0056Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_fourth, w150D7Samples0056Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0056_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_fifth, w150D7Samples0056Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
