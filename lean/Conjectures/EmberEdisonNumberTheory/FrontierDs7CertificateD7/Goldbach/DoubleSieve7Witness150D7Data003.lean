import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D7Data003 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0057Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5050, 5339, 5390, 5492, 5849, 6138, 6342], 11⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk01_first : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk01_second : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk01_third : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk01_fourth : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk01_fifth : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0057Chunk02 : List (SampleRow 7) := [
  ⟨⟨![9984, 10273, 10341, 10579, 10783, 11446, 12194], 21⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk02_first : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk02_second : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk02_third : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk02_fourth : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057Chunk02_fifth : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0057 : List (SampleRow 7) :=
  w150D7Samples0057Chunk01 ++ w150D7Samples0057Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057_first {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_first, w150D7Samples0057Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057_second {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_second, w150D7Samples0057Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057_third {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_third, w150D7Samples0057Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_fourth, w150D7Samples0057Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0057_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_fifth, w150D7Samples0057Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0058Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7956, 8245, 8313, 8653, 8857, 9316, 9860], 17⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk01_first : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk01_second : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk01_third : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk01_fourth : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk01_fifth : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0058Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7044, 7384, 7452, 7486, 7690, 8149, 8795], 15⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk02_first : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk02_second : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk02_third : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk02_fourth : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058Chunk02_fifth : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0058 : List (SampleRow 7) :=
  w150D7Samples0058Chunk01 ++ w150D7Samples0058Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058_first {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_first, w150D7Samples0058Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058_second {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_second, w150D7Samples0058Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058_third {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_third, w150D7Samples0058Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_fourth, w150D7Samples0058Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0058_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_fifth, w150D7Samples0058Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0059Chunk01 : List (SampleRow 7) := [
  ⟨⟨![17773, 17977, 18147, 18402, 19405, 20119, 21377], 37⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059Chunk01_first : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059Chunk01_second : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059Chunk01_third : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059Chunk01_fourth : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059Chunk01_fifth : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0059 : List (SampleRow 7) :=
  w150D7Samples0059Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059_first {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059_second {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059_third {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0059_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0060Chunk01 : List (SampleRow 7) := [
  ⟨⟨![15255, 15459, 15629, 15986, 16955, 17465, 18451], 32⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060Chunk01_first : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060Chunk01_second : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060Chunk01_third : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060Chunk01_fourth : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060Chunk01_fifth : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0060 : List (SampleRow 7) :=
  w150D7Samples0060Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060_first {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060_second {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060_third {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0060_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0061Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11352, 11556, 11777, 11879, 12848, 13154, 13834], 24⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061Chunk01_first : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061Chunk01_second : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061Chunk01_third : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061Chunk01_fourth : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061Chunk01_fifth : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0061 : List (SampleRow 7) :=
  w150D7Samples0061Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061_first {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061_second {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061_third {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0061_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0062Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14343, 14547, 14785, 15040, 15601, 16281, 17403], 30⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062Chunk01_first : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062Chunk01_second : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062Chunk01_third : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062Chunk01_fourth : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062Chunk01_fifth : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0062 : List (SampleRow 7) :=
  w150D7Samples0062Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062_first {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062_second {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062_third {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0062_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0063Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11825, 12029, 12267, 12624, 13151, 13627, 14477], 25⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063Chunk01_first : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063Chunk01_second : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063Chunk01_third : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063Chunk01_fourth : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063Chunk01_fifth : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0063 : List (SampleRow 7) :=
  w150D7Samples0063Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063_first {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063_second {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063_third {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0063_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0064Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7922, 8126, 8415, 8517, 9044, 9316, 9860], 17⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk01_first : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk01_second : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk01_third : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk01_fourth : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk01_fifth : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0064Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7990, 8228, 8279, 8381, 9146, 9384, 9792], 17⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk02_first : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk02_second : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk02_third : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk02_fourth : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064Chunk02_fifth : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0064 : List (SampleRow 7) :=
  w150D7Samples0064Chunk01 ++ w150D7Samples0064Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064_first {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_first, w150D7Samples0064Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064_second {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_second, w150D7Samples0064Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064_third {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_third, w150D7Samples0064Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_fourth, w150D7Samples0064Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0064_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_fifth, w150D7Samples0064Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0065Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10981, 11219, 11287, 11576, 11865, 12477, 13395], 23⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065Chunk01_first : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065Chunk01_second : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065Chunk01_third : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065Chunk01_fourth : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065Chunk01_fifth : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0065 : List (SampleRow 7) :=
  w150D7Samples0065Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065_first {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065_second {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065_third {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0065_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0066Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8463, 8701, 8769, 9160, 9415, 9823, 10469], 18⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk01_first : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk01_second : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk01_third : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk01_fourth : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk01_fifth : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0066Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7078, 7367, 7435, 7469, 7707, 8115, 8829], 15⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk02_first : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk02_second : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk02_third : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk02_fourth : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066Chunk02_fifth : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0066 : List (SampleRow 7) :=
  w150D7Samples0066Chunk01 ++ w150D7Samples0066Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066_first {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_first, w150D7Samples0066Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066_second {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_second, w150D7Samples0066Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066_third {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_third, w150D7Samples0066Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_fourth, w150D7Samples0066Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0066_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_fifth, w150D7Samples0066Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0067Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6673, 6707, 6758, 6860, 7574, 7812, 8016], 14⟩, ⟨⟨0, 267769552⟩, ⟨0, 336000000⟩, ⟨0, 97025892⟩, ⟨713333650, 0⟩, ⟨189086964, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067Chunk01_first : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067Chunk01_second : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067Chunk01_third : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067Chunk01_fourth : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067Chunk01_fifth : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0067 : List (SampleRow 7) :=
  w150D7Samples0067Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067_first {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067_second {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067_third {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0067_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0068Chunk01 : List (SampleRow 7) := [
  ⟨⟨![13533, 13567, 13635, 14264, 14349, 14961, 16491], 28⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068Chunk01_first : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068Chunk01_second : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068Chunk01_third : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068Chunk01_fourth : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068Chunk01_fifth : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0068 : List (SampleRow 7) :=
  w150D7Samples0068Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068_first {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068_second {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068_third {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0068_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0069Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7619, 7653, 7721, 8248, 8299, 8707, 9353], 16⟩, ⟨⟨0, 267769552⟩, ⟨0, 336000000⟩, ⟨0, 97025892⟩, ⟨713333650, 0⟩, ⟨189086964, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk01_first : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk01_second : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk01_third : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk01_fourth : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk01_fifth : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0069Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8194, 8279, 8347, 8585, 8619, 9027, 10149], 17⟩, ⟨⟨0, 267769552⟩, ⟨0, 336000000⟩, ⟨0, 97025892⟩, ⟨713333650, 0⟩, ⟨189086964, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk02_first : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk02_second : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk02_third : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk02_fourth : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069Chunk02_fifth : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0069 : List (SampleRow 7) :=
  w150D7Samples0069Chunk01 ++ w150D7Samples0069Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069_first {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_first, w150D7Samples0069Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069_second {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_second, w150D7Samples0069Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069_third {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_third, w150D7Samples0069Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_fourth, w150D7Samples0069Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0069_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_fifth, w150D7Samples0069Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0070Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8701, 8752, 8871, 9075, 9109, 9517, 10775], 18⟩, ⟨⟨0, 242923398⟩, ⟨0, 288000000⟩, ⟨0, 70051532⟩, ⟨700000316, 0⟩, ⟨166293376, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk01_first : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk01_second : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk01_third : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk01_fourth : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk01_fifth : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0070Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10729, 10780, 10831, 11035, 11069, 11477, 13279], 22⟩, ⟨⟨0, 218077244⟩, ⟨0, 240000000⟩, ⟨0, 43077172⟩, ⟨686666982, 0⟩, ⟨143499788, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk02_first : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk02_second : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk02_third : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk02_fourth : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070Chunk02_fifth : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0070 : List (SampleRow 7) :=
  w150D7Samples0070Chunk01 ++ w150D7Samples0070Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070_first {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_first, w150D7Samples0070Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070_second {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_second, w150D7Samples0070Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070_third {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_third, w150D7Samples0070Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_fourth, w150D7Samples0070Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0070_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_fifth, w150D7Samples0070Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0071Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10423, 10627, 10729, 10780, 11783, 11987, 12871], 22⟩, ⟨⟨0, 380231088⟩, ⟨0, 528000000⟩, ⟨0, 216461792⟩, ⟨743333656, 0⟩, ⟨288274136, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk01_first : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk01_second : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk01_third : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk01_fourth : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk01_fifth : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0071Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10389, 10593, 10695, 10848, 11817, 12021, 12837], 22⟩, ⟨⟨0, 355384934⟩, ⟨0, 480000000⟩, ⟨0, 189487432⟩, ⟨730000322, 0⟩, ⟨265480548, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk02_first : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk02_second : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk02_third : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk02_fourth : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071Chunk02_fifth : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0071 : List (SampleRow 7) :=
  w150D7Samples0071Chunk01 ++ w150D7Samples0071Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071_first {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_first, w150D7Samples0071Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071_second {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_second, w150D7Samples0071Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071_third {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_third, w150D7Samples0071Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_fourth, w150D7Samples0071Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0071_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_fifth, w150D7Samples0071Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0072Chunk01 : List (SampleRow 7) := [
  ⟨⟨![9882, 10086, 10239, 10341, 11310, 11514, 12228], 21⟩, ⟨⟨0, 330538780⟩, ⟨0, 432000000⟩, ⟨0, 162513072⟩, ⟨716666988, 0⟩, ⟨242686960, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk01_first : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk01_second : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk01_third : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk01_fourth : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk01_fifth : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0072Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7483, 7687, 7857, 7908, 8503, 8707, 9455], 16⟩, ⟨⟨0, 355384934⟩, ⟨0, 480000000⟩, ⟨0, 189487432⟩, ⟨730000322, 0⟩, ⟨265480548, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk02_first : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk02_second : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk02_third : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk02_fourth : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072Chunk02_fifth : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0072 : List (SampleRow 7) :=
  w150D7Samples0072Chunk01 ++ w150D7Samples0072Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072_first {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_first, w150D7Samples0072Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072_second {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_second, w150D7Samples0072Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072_third {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_third, w150D7Samples0072Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_fourth, w150D7Samples0072Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0072_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_fifth, w150D7Samples0072Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0073Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7449, 7653, 7823, 7976, 8537, 8741, 9421], 16⟩, ⟨⟨0, 330538780⟩, ⟨0, 432000000⟩, ⟨0, 162513072⟩, ⟨716666988, 0⟩, ⟨242686960, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk01_first : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk01_second : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk01_third : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk01_fourth : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk01_fifth : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0073Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6942, 7146, 7367, 7469, 8030, 8234, 8812], 15⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk02_first : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk02_second : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk02_third : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk02_fourth : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073Chunk02_fifth : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0073 : List (SampleRow 7) :=
  w150D7Samples0073Chunk01 ++ w150D7Samples0073Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073_first {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_first, w150D7Samples0073Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073_second {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_second, w150D7Samples0073Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073_third {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_third, w150D7Samples0073Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_fourth, w150D7Samples0073Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0073_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_fifth, w150D7Samples0073Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0074Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7956, 8194, 8245, 8347, 9180, 9384, 9894], 17⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk01_first : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk01_second : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk01_third : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk01_fourth : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk01_fifth : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0074Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5557, 5795, 5863, 5948, 6339, 6543, 7155], 12⟩, ⟨⟨0, 330538780⟩, ⟨0, 432000000⟩, ⟨0, 162513072⟩, ⟨716666988, 0⟩, ⟨242686960, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk02_first : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk02_second : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk02_third : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk02_fourth : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074Chunk02_fifth : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0074 : List (SampleRow 7) :=
  w150D7Samples0074Chunk01 ++ w150D7Samples0074Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074_first {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_first, w150D7Samples0074Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074_second {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_second, w150D7Samples0074Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074_third {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_third, w150D7Samples0074Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_fourth, w150D7Samples0074Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0074_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_fifth, w150D7Samples0074Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0075Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5523, 5761, 5829, 6016, 6373, 6577, 7121], 12⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk01_first : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk01_second : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk01_third : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk01_fourth : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk01_fifth : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0075Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5050, 5339, 5407, 5441, 5781, 5985, 6597], 11⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk02_first : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk02_second : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk02_third : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk02_fourth : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075Chunk02_fifth : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0075 : List (SampleRow 7) :=
  w150D7Samples0075Chunk01 ++ w150D7Samples0075Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075_first {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_first, w150D7Samples0075Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075_second {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_second, w150D7Samples0075Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075_third {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_third, w150D7Samples0075Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_fourth, w150D7Samples0075Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0075_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_fifth, w150D7Samples0075Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0076Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6639, 6673, 6724, 6826, 7608, 7812, 8118], 14⟩, ⟨⟨0, 280846472⟩, ⟨0, 336000000⟩, ⟨0, 108564352⟩, ⟨690000320, 0⟩, ⟨197099784, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076Chunk01_first : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076Chunk01_second : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076Chunk01_third : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076Chunk01_fourth : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076Chunk01_fifth : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0076 : List (SampleRow 7) :=
  w150D7Samples0076Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076_first {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076_second {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076_third {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0076_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0077Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8109, 8143, 8211, 8636, 8823, 9027, 10251], 17⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077Chunk01_first : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077Chunk01_second : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077Chunk01_third : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077Chunk01_fourth : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077Chunk01_fifth : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0077 : List (SampleRow 7) :=
  w150D7Samples0077Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077_first {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077_second {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077_third {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0077_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0078Chunk01 : List (SampleRow 7) := [
  ⟨⟨![4679, 4713, 4781, 5104, 5257, 5461, 6005], 10⟩, ⟨⟨0, 280846472⟩, ⟨0, 336000000⟩, ⟨0, 108564352⟩, ⟨690000320, 0⟩, ⟨197099784, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk01_first : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk01_second : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk01_third : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk01_fourth : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk01_fifth : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0078Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6166, 6251, 6319, 6557, 6693, 6897, 7917], 13⟩, ⟨⟨0, 280846472⟩, ⟨0, 336000000⟩, ⟨0, 108564352⟩, ⟨690000320, 0⟩, ⟨197099784, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk02_first : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk02_second : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk02_third : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk02_fourth : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078Chunk02_fifth : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0078 : List (SampleRow 7) :=
  w150D7Samples0078Chunk01 ++ w150D7Samples0078Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078_first {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_first, w150D7Samples0078Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078_second {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_second, w150D7Samples0078Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078_third {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_third, w150D7Samples0078Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_fourth, w150D7Samples0078Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0078_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_fifth, w150D7Samples0078Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0079Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6673, 6724, 6843, 7047, 7183, 7387, 8543], 14⟩, ⟨⟨0, 256000318⟩, ⟨0, 288000000⟩, ⟨0, 81589992⟩, ⟨676666986, 0⟩, ⟨174306196, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk01_first : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk01_second : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk01_third : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk01_fourth : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk01_fifth : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0079Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8701, 8752, 8803, 9007, 9143, 9347, 11047], 18⟩, ⟨⟨0, 231154164⟩, ⟨0, 240000000⟩, ⟨0, 54615632⟩, ⟨663333652, 0⟩, ⟨151512608, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk02_first : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk02_second : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk02_third : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk02_fourth : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079Chunk02_fifth : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0079 : List (SampleRow 7) :=
  w150D7Samples0079Chunk01 ++ w150D7Samples0079Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079_first {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_first, w150D7Samples0079Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079_second {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_second, w150D7Samples0079Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079_third {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_third, w150D7Samples0079Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_fourth, w150D7Samples0079Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0079_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_fifth, w150D7Samples0079Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0080Chunk01 : List (SampleRow 7) := [
  ⟨⟨![3699, 3733, 3784, 3886, 4396, 4600, 4702], 8⟩, ⟨⟨0, 293923392⟩, ⟨0, 336000000⟩, ⟨0, 120102812⟩, ⟨666666990, 0⟩, ⟨205112604, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk01_first : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk01_second : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk01_third : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk01_fourth : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk01_fifth : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0080Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7112, 7146, 7214, 7656, 7758, 7962, 9152], 15⟩, ⟨⟨0, 318769546⟩, ⟨0, 384000000⟩, ⟨0, 147077172⟩, ⟨680000324, 0⟩, ⟨227906192, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk02_first : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk02_second : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk02_third : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk02_fourth : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080Chunk02_fifth : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0080 : List (SampleRow 7) :=
  w150D7Samples0080Chunk01 ++ w150D7Samples0080Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080_first {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_first, w150D7Samples0080Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080_second {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_second, w150D7Samples0080Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080_third {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_third, w150D7Samples0080Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_fourth, w150D7Samples0080Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0080_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_fifth, w150D7Samples0080Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0081Chunk01 : List (SampleRow 7) := [
  ⟨⟨![4172, 4206, 4274, 4614, 4716, 4920, 5498], 9⟩, ⟨⟨0, 293923392⟩, ⟨0, 336000000⟩, ⟨0, 120102812⟩, ⟨666666990, 0⟩, ⟨205112604, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk01_first : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk01_second : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk01_third : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk01_fourth : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk01_fifth : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0081Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6132, 6217, 6285, 6591, 6693, 6897, 7985], 13⟩, ⟨⟨0, 293923392⟩, ⟨0, 336000000⟩, ⟨0, 120102812⟩, ⟨666666990, 0⟩, ⟨205112604, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk02_first : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk02_second : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk02_third : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk02_fourth : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081Chunk02_fifth : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0081 : List (SampleRow 7) :=
  w150D7Samples0081Chunk01 ++ w150D7Samples0081Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081_first {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_first, w150D7Samples0081Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081_second {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_second, w150D7Samples0081Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081_third {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_third, w150D7Samples0081Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_fourth, w150D7Samples0081Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0081_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_fifth, w150D7Samples0081Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0082Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6639, 6690, 6809, 7081, 7183, 7387, 8611], 14⟩, ⟨⟨0, 269077238⟩, ⟨0, 288000000⟩, ⟨0, 93128452⟩, ⟨653333656, 0⟩, ⟨182319016, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk01_first : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk01_second : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk01_third : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk01_fourth : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk01_fifth : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0082Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8667, 8718, 8769, 9041, 9143, 9347, 11115], 18⟩, ⟨⟨0, 244231084⟩, ⟨0, 240000000⟩, ⟨0, 66154092⟩, ⟨640000322, 0⟩, ⟨159525428, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk02_first : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk02_second : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk02_third : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk02_fourth : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082Chunk02_fifth : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0082 : List (SampleRow 7) :=
  w150D7Samples0082Chunk01 ++ w150D7Samples0082Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082_first {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_first, w150D7Samples0082Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082_second {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_second, w150D7Samples0082Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082_third {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_third, w150D7Samples0082Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_fourth, w150D7Samples0082Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0082_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_fifth, w150D7Samples0082Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0083Chunk01 : List (SampleRow 7) := [
  ⟨⟨![3699, 3750, 3920, 3988, 4090, 4294, 5059], 8⟩, ⟨⟨0, 282154158⟩, ⟨0, 288000000⟩, ⟨0, 104666912⟩, ⟨630000326, 0⟩, ⟨190331836, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk01_first : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk01_second : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk01_third : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk01_fourth : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk01_fifth : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0083Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5727, 5778, 5880, 5948, 6050, 6254, 7563], 12⟩, ⟨⟨0, 257308004⟩, ⟨0, 240000000⟩, ⟨0, 77692552⟩, ⟨616666992, 0⟩, ⟨167538248, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk02_first : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk02_second : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk02_third : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk02_fourth : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083Chunk02_fifth : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Samples0083 : List (SampleRow 7) :=
  w150D7Samples0083Chunk01 ++ w150D7Samples0083Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083_first {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_first, w150D7Samples0083Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083_second {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_second, w150D7Samples0083Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083_third {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_third, w150D7Samples0083Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_fourth, w150D7Samples0083Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Samples0083_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_fifth, w150D7Samples0083Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
