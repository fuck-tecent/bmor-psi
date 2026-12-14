import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data009 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0237Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3664, 5296, 5424, 6712, 7704], 8⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 141230794⟩, ⟨149333344, 0⟩, ⟨173953844, 0⟩⟩⟩,
  ⟨⟨![2288, 3308, 3388, 3938, 5078], 5⟩, ⟨⟨6307668, 0⟩, ⟨0, 0⟩, ⟨0, 138923102⟩, ⟨149333344, 0⟩, ⟨173953844, 0⟩⟩⟩,
  ⟨⟨![2288, 3308, 3388, 4504, 4512], 5⟩, ⟨⟨6307676, 0⟩, ⟨0, 0⟩, ⟨0, 138923098⟩, ⟨144000010, 0⟩, ⟨178482690, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk01_first : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk01_second : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk01_third : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk01_fourth : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk01_fifth : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0237Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4812, 6648, 7946, 8078, 8516], 10⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨48000000, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2292, 3312, 3936, 3948, 4512], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨32000000, 0⟩, ⟨3687174, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk02_first : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk02_second : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk02_third : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk02_fourth : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237Chunk02_fifth : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0237 : List (SampleRow 5) :=
  w150D5Samples0237Chunk01 ++ w150D5Samples0237Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237_first {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_first, w150D5Samples0237Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237_second {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_second, w150D5Samples0237Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237_third {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_third, w150D5Samples0237Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_fourth, w150D5Samples0237Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0237_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_fifth, w150D5Samples0237Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0238Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4896, 5384, 5392, 5400, 7728], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615354, 0⟩, ⟨0, 91999982⟩, ⟨19585860, 0⟩⟩⟩,
  ⟨⟨![4104, 5384, 5392, 5400, 8520], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615354, 0⟩, ⟨0, 91999982⟩, ⟨19585860, 0⟩⟩⟩,
  ⟨⟨![3216, 4708, 4716, 4724, 7836], 7⟩, ⟨⟨133615358, 0⟩, ⟨124000000, 0⟩, ⟨138384584, 0⟩, ⟨0, 91999982⟩, ⟨19585866, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk01_first : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk01_second : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk01_third : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk01_fourth : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk01_fifth : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0238Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5666, 6060, 6072, 6800, 7802], 9⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076956⟩, ⟨46666692, 0⟩, ⟨52002116, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk02_first : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk02_second : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk02_third : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk02_fourth : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238Chunk02_fifth : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0238 : List (SampleRow 5) :=
  w150D5Samples0238Chunk01 ++ w150D5Samples0238Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238_first {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_first, w150D5Samples0238Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238_second {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_second, w150D5Samples0238Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238_third {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_third, w150D5Samples0238Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_fourth, w150D5Samples0238Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0238_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_fifth, w150D5Samples0238Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0239Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4912, 5384, 5400, 5920, 7184], 8⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨44000026, 0⟩, ⟨40482884, 0⟩⟩⟩,
  ⟨⟨![4904, 5392, 5400, 5912, 7192], 8⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨41333360, 0⟩, ⟨28963652, 0⟩⟩⟩,
  ⟨⟨![7320, 8080, 8096, 8832, 10872], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨17333360, 0⟩, ⟨28963652, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239Chunk01_first : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239Chunk01_second : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239Chunk01_third : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239Chunk01_fourth : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239Chunk01_fifth : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0239 : List (SampleRow 5) :=
  w150D5Samples0239Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239_first {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239_second {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239_third {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0239_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0240Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7596, 9428, 9448, 10356, 13572], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨17333360, 0⟩, ⟨28963652, 0⟩⟩⟩,
  ⟨⟨![6102, 6728, 6744, 6784, 9642], 10⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615360, 0⟩, ⟨0, 118666640⟩, ⟨20117498, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240Chunk01_first : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240Chunk01_second : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240Chunk01_third : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240Chunk01_fourth : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240Chunk01_fifth : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0240 : List (SampleRow 5) :=
  w150D5Samples0240Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240_first {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240_second {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240_third {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0240_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0241Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4410, 6060, 6072, 6426, 9432], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨17333360, 0⟩, ⟨28963652, 0⟩⟩⟩,
  ⟨⟨![5094, 6728, 6744, 6784, 10650], 10⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615360, 0⟩, ⟨0, 118666640⟩, ⟨20117498, 0⟩⟩⟩,
  ⟨⟨![3204, 4708, 4720, 4744, 7824], 7⟩, ⟨⟨133615358, 0⟩, ⟨124000000, 0⟩, ⟨138384590, 0⟩, ⟨0, 118666640⟩, ⟨20117502, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241Chunk01_first : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241Chunk01_second : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241Chunk01_third : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241Chunk01_fourth : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241Chunk01_fifth : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0241 : List (SampleRow 5) :=
  w150D5Samples0241Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241_first {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241_second {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241_third {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0241_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0242Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7038, 8080, 8096, 9796, 10190], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076962⟩, ⟨62666682, 0⟩, ⟨34259380, 0⟩⟩⟩,
  ⟨⟨![4100, 5384, 5400, 6732, 7184], 8⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538500⟩, ⟨54666682, 0⟩, ⟨23804250, 0⟩⟩⟩,
  ⟨⟨![2284, 3364, 3376, 4486, 4490], 5⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨46666682, 0⟩, ⟨13349120, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk01_first : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk01_second : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk01_third : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk01_fourth : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk01_fifth : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0242Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4088, 5392, 5400, 6728, 7192], 8⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨46666682, 0⟩, ⟨13349120, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk02_first : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk02_second : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk02_third : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk02_fourth : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242Chunk02_fifth : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0242 : List (SampleRow 5) :=
  w150D5Samples0242Chunk01 ++ w150D5Samples0242Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242_first {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_first, w150D5Samples0242Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242_second {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_second, w150D5Samples0242Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242_third {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_third, w150D5Samples0242Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_fourth, w150D5Samples0242Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0242_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_fifth, w150D5Samples0242Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0243Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6096, 8080, 8096, 10056, 10872], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨22666682, 0⟩, ⟨13349120, 0⟩⟩⟩,
  ⟨⟨![4398, 6060, 6072, 7368, 8502], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨22666682, 0⟩, ⟨13349120, 0⟩⟩⟩,
  ⟨⟨![6416, 6744, 7460, 7644, 7736], 10⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000038, 0⟩, ⟨68017942, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243Chunk01_first : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243Chunk01_second : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243Chunk01_third : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243Chunk01_fourth : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243Chunk01_fifth : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0243 : List (SampleRow 5) :=
  w150D5Samples0243Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243_first {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243_second {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243_third {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0243_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0244Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5096, 5392, 5828, 6012, 6472], 8⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨40000032, 0⟩, ⟨58261956, 0⟩⟩⟩,
  ⟨⟨![7552, 8088, 8404, 9064, 10092], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333366, 0⟩, ⟨45704264, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244Chunk01_first : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244Chunk01_second : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244Chunk01_third : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244Chunk01_fourth : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244Chunk01_fifth : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0244 : List (SampleRow 5) :=
  w150D5Samples0244Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244_first {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244_second {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244_third {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0244_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0245Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8370, 9432, 9956, 10338, 12304], 14⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666700, 0⟩, ⟨33146572, 0⟩⟩⟩,
  ⟨⟨![7478, 8772, 9244, 9622, 11684], 13⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨29333366, 0⟩, ⟨21973494, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245Chunk01_first : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245Chunk01_second : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245Chunk01_third : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245Chunk01_fourth : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245Chunk01_fifth : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0245 : List (SampleRow 5) :=
  w150D5Samples0245Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245_first {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245_second {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245_third {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0245_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0246Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10044, 12132, 12906, 13410, 16308], 18⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333366, 0⟩, ⟨21973494, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246Chunk01_first : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246Chunk01_second : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246Chunk01_third : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246Chunk01_fourth : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246Chunk01_fifth : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0246 : List (SampleRow 5) :=
  w150D5Samples0246Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246_first {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246_second {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246_third {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0246_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0247Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9318, 12128, 12674, 13358, 17322], 18⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333366, 0⟩, ⟨21973494, 0⟩⟩⟩,
  ⟨⟨![4876, 5384, 5412, 5420, 7708], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615364, 0⟩, ⟨0, 130666634⟩, ⟨13473494, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247Chunk01_first : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247Chunk01_second : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247Chunk01_third : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247Chunk01_fourth : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247Chunk01_fifth : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0247 : List (SampleRow 5) :=
  w150D5Samples0247Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247_first {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247_second {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247_third {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0247_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0248Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4866, 6736, 6868, 7084, 10446], 10⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333366, 0⟩, ⟨21973494, 0⟩⟩⟩,
  ⟨⟨![4064, 5384, 5412, 5420, 8520], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615364, 0⟩, ⟨0, 130666634⟩, ⟨13473494, 0⟩⟩⟩,
  ⟨⟨![2284, 3364, 3382, 3386, 5584], 5⟩, ⟨⟨133615358, 0⟩, ⟨124000000, 0⟩, ⟨138384594, 0⟩, ⟨0, 130666634⟩, ⟨13473496, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248Chunk01_first : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248Chunk01_second : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248Chunk01_third : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248Chunk01_fourth : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248Chunk01_fifth : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0248 : List (SampleRow 5) :=
  w150D5Samples0248Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248_first {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248_second {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248_third {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0248_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0249Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7148, 8088, 8368, 9670, 9926], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333358, 0⟩, ⟨34525202, 0⟩⟩⟩,
  ⟨⟨![5122, 6736, 7200, 8190, 8752], 10⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨45333358, 0⟩, ⟨23031612, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249Chunk01_first : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249Chunk01_second : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249Chunk01_third : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249Chunk01_fourth : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249Chunk01_fifth : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0249 : List (SampleRow 5) :=
  w150D5Samples0249Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249_first {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249_second {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249_third {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0249_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0250Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4788, 6736, 7420, 8414, 8642], 10⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨37333358, 0⟩, ⟨11538022, 0⟩⟩⟩,
  ⟨⟨![4430, 6072, 6410, 7400, 8088], 9⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨34666692, 0⟩, ⟨13634176, 0⟩⟩⟩,
  ⟨⟨![5880, 8088, 8520, 9840, 10872], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨10666692, 0⟩, ⟨13634176, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250Chunk01_first : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250Chunk01_second : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250Chunk01_third : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250Chunk01_fourth : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250Chunk01_fifth : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0250 : List (SampleRow 5) :=
  w150D5Samples0250Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250_first {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250_second {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250_third {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0250_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0251Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3840, 5392, 5600, 6480, 7488], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨10666692, 0⟩, ⟨13634176, 0⟩⟩⟩,
  ⟨⟨![4784, 6744, 8008, 8120, 8344], 10⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨48000014, 0⟩, ⟨0, 14⟩⟩⟩,
  ⟨⟨![6302, 6979, 7404, 7600, 7715], 10⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨32000042, 0⟩, ⟨48326928, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk01_first : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk01_second : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk01_third : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk01_fourth : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk01_fifth : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0251Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4982, 5576, 5781, 5977, 6484], 8⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨48000038, 0⟩, ⟨45134616, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk02_first : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk02_second : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk02_third : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk02_fourth : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251Chunk02_fifth : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0251 : List (SampleRow 5) :=
  w150D5Samples0251Chunk01 ++ w150D5Samples0251Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251_first {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_first, w150D5Samples0251Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251_second {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_second, w150D5Samples0251Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251_third {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_third, w150D5Samples0251Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_fourth, w150D5Samples0251Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0251_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_fifth, w150D5Samples0251Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0252Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5548, 6210, 6352, 6784, 7506], 9⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076946⟩, ⟨42666704, 0⟩, ⟨32923078, 0⟩⟩⟩,
  ⟨⟨![4684, 5526, 5770, 5896, 6924], 8⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538486⟩, ⟨37333370, 0⟩, ⟨20711540, 0⟩⟩⟩,
  ⟨⟨![7824, 9711, 10049, 10358, 12458], 14⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨32000036, 0⟩, ⟨8500002, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252Chunk01_first : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252Chunk01_second : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252Chunk01_third : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252Chunk01_fourth : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252Chunk01_fifth : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0252 : List (SampleRow 5) :=
  w150D5Samples0252Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252_first {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252_second {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252_third {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0252_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0253Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7400, 9708, 10124, 10496, 12672], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨8000036, 0⟩, ⟨8500002, 0⟩⟩⟩,
  ⟨⟨![5416, 7585, 7832, 8233, 10534], 11⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨8000036, 0⟩, ⟨8500002, 0⟩⟩⟩,
  ⟨⟨![2382, 3414, 3465, 3567, 5172], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨8000036, 0⟩, ⟨8500002, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253Chunk01_first : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253Chunk01_second : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253Chunk01_third : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253Chunk01_fourth : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253Chunk01_fifth : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0253 : List (SampleRow 5) :=
  w150D5Samples0253Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253_first {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253_second {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253_third {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0253_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0254Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4684, 5526, 5652, 6406, 6532], 8⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076948⟩, ⟨58666698, 0⟩, ⟨28307690, 0⟩⟩⟩,
  ⟨⟨![2500, 3490, 3710, 4040, 4260], 5⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨48000032, 0⟩, ⟨17871794, 0⟩⟩⟩,
  ⟨⟨![2390, 3490, 3820, 4095, 4205], 5⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨37333366, 0⟩, ⟨7435898, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk01_first : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk01_second : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk01_third : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk01_fourth : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk01_fifth : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0254Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3864, 5571, 5787, 6504, 7074], 8⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨37333366, 0⟩, ⟨7435898, 0⟩⟩⟩,
  ⟨⟨![3848, 5508, 5708, 6488, 7248], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨13333366, 0⟩, ⟨7435898, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk02_first : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk02_second : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk02_third : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk02_fourth : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254Chunk02_fifth : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0254 : List (SampleRow 5) :=
  w150D5Samples0254Chunk01 ++ w150D5Samples0254Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254_first {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_first, w150D5Samples0254Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254_second {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_second, w150D5Samples0254Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254_third {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_third, w150D5Samples0254Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_fourth, w150D5Samples0254Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0254_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_fifth, w150D5Samples0254Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0255Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2374, 3427, 3521, 4024, 4654], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨13333366, 0⟩, ⟨7435898, 0⟩⟩⟩,
  ⟨⟨![3302, 4842, 5612, 5667, 5777], 7⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨48000026, 0⟩, ⟨3173076, 0⟩⟩⟩,
  ⟨⟨![3312, 3324, 3336, 3348, 4680], 5⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨493846126, 0⟩, ⟨0, 544000044⟩, ⟨10630780, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk01_first : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk01_second : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk01_third : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk01_fourth : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk01_fifth : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0255Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4694, 4698, 4700, 4728, 6380], 7⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨493846126, 0⟩, ⟨0, 544000030⟩, ⟨8665376, 0⟩⟩⟩,
  ⟨⟨![7982, 8010, 8036, 8096, 11076], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨493846126, 0⟩, ⟨0, 544000030⟩, ⟨8665376, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk02_first : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk02_second : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk02_third : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk02_fourth : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255Chunk02_fifth : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0255 : List (SampleRow 5) :=
  w150D5Samples0255Chunk01 ++ w150D5Samples0255Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255_first {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_first, w150D5Samples0255Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255_second {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_second, w150D5Samples0255Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255_third {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_third, w150D5Samples0255Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_fourth, w150D5Samples0255Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0255_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_fifth, w150D5Samples0255Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0256Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5304, 5328, 5352, 5952, 6864], 8⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨101999968, 0⟩, ⟨0, 104000024⟩, ⟨35769238, 0⟩⟩⟩,
  ⟨⟨![3312, 3324, 3336, 3516, 4512], 5⟩, ⟨⟨9230744, 0⟩, ⟨0, 0⟩, ⟨101999974, 0⟩, ⟨0, 128000024⟩, ⟨46830778, 0⟩⟩⟩,
  ⟨⟨![3312, 3324, 3348, 3492, 4524], 5⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨111538436, 0⟩, ⟨0, 130666690⟩, ⟨34108982, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk01_first : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk01_second : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk01_third : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk01_fourth : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk01_fifth : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0256Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3312, 3336, 3348, 3468, 4536], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨121076898, 0⟩, ⟨0, 133333356⟩, ⟨21387186, 0⟩⟩⟩,
  ⟨⟨![6674, 6690, 6704, 6828, 9104], 10⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615360, 0⟩, ⟨0, 136000022⟩, ⟨8665390, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk02_first : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk02_second : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk02_third : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk02_fourth : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256Chunk02_fifth : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0256 : List (SampleRow 5) :=
  w150D5Samples0256Chunk01 ++ w150D5Samples0256Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256_first {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_first, w150D5Samples0256Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256_second {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_second, w150D5Samples0256Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256_third {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_third, w150D5Samples0256Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_fourth, w150D5Samples0256Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0256_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_fifth, w150D5Samples0256Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0257Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7310, 7338, 7364, 7496, 10092], 11⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615360, 0⟩, ⟨0, 136000022⟩, ⟨8665390, 0⟩⟩⟩,
  ⟨⟨![5304, 5328, 5352, 6348, 6468], 8⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨101999962, 0⟩, ⟨0, 88000036⟩, ⟨28307698, 0⟩⟩⟩,
  ⟨⟨![4686, 4698, 4716, 4728, 6372], 7⟩, ⟨⟨0, 4615408⟩, ⟨248000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 529333350⟩, ⟨12387158, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257Chunk01_first : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257Chunk01_second : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257Chunk01_third : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257Chunk01_fourth : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257Chunk01_fifth : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0257 : List (SampleRow 5) :=
  w150D5Samples0257Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257_first {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257_second {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257_third {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0257_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0258Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7302, 7350, 7408, 7424, 10116], 11⟩, ⟨⟨0, 4615408⟩, ⟨248000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 529333350⟩, ⟨12387158, 0⟩⟩⟩,
  ⟨⟨![7968, 8016, 8088, 8892, 10236], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨101999968, 0⟩, ⟨0, 104000010⟩, ⟨40909822, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258Chunk01_first : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258Chunk01_second : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258Chunk01_third : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258Chunk01_fourth : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258Chunk01_fifth : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0258 : List (SampleRow 5) :=
  w150D5Samples0258Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258_first {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258_second {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258_third {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0258_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0259Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5976, 6012, 6072, 6252, 8088], 9⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨111538430, 0⟩, ⟨0, 106666676⟩, ⟨30798282, 0⟩⟩⟩,
  ⟨⟨![5304, 5328, 5392, 5552, 7224], 8⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨111538436, 0⟩, ⟨0, 130666676⟩, ⟨38172642, 0⟩⟩⟩,
  ⟨⟨![5304, 5352, 5392, 5504, 7248], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨121076898, 0⟩, ⟨0, 133333342⟩, ⟨25545078, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259Chunk01_first : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259Chunk01_second : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259Chunk01_third : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259Chunk01_fourth : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259Chunk01_fifth : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0259 : List (SampleRow 5) :=
  w150D5Samples0259Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259_first {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259_second {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259_third {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0259_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0260Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7998, 8034, 8088, 8172, 10908], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615360, 0⟩, ⟨0, 136000008⟩, ⟨12917514, 0⟩⟩⟩,
  ⟨⟨![7950, 8010, 8088, 8160, 10992], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615360, 0⟩, ⟨0, 136000008⟩, ⟨12917514, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260Chunk01_first : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260Chunk01_second : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260Chunk01_third : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260Chunk01_fourth : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260Chunk01_fifth : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0260 : List (SampleRow 5) :=
  w150D5Samples0260Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260_first {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260_second {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260_third {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0260_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0261Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7968, 8016, 8088, 9498, 9630], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨101999962, 0⟩, ⟨0, 88000022⟩, ⟨28307684, 0⟩⟩⟩,
  ⟨⟨![5976, 6012, 6579, 6849, 6984], 9⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000004, 0⟩, ⟨50111546, 0⟩⟩⟩,
  ⟨⟨![5976, 6012, 6399, 6669, 7344], 9⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨39999996, 0⟩, ⟨45496158, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261Chunk01_first : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261Chunk01_second : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261Chunk01_third : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261Chunk01_fourth : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261Chunk01_fifth : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0261 : List (SampleRow 5) :=
  w150D5Samples0261Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261_first {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261_second {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261_third {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0261_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0262Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7968, 8016, 8232, 8892, 10092], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333330, 0⟩, ⟨34346158, 0⟩⟩⟩,
  ⟨⟨![7968, 8016, 8196, 8304, 10716], 12⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666664, 0⟩, ⟨23196158, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262Chunk01_first : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262Chunk01_second : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262Chunk01_third : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262Chunk01_fourth : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262Chunk01_fifth : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0262 : List (SampleRow 5) :=
  w150D5Samples0262Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262_first {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262_second {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262_third {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0262_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0263Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5304, 5328, 5440, 5504, 7224], 8⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538484⟩, ⟨10666664, 0⟩, ⟨30570518, 0⟩⟩⟩,
  ⟨⟨![5304, 5352, 5428, 5468, 7248], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 125333336⟩, ⟨18289108, 0⟩⟩⟩,
  ⟨⟨![5988, 6020, 6096, 6120, 8176], 9⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨0, 261333336⟩, ⟨6007698, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk01_first : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk01_second : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk01_third : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk01_fourth : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk01_fifth : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0263Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5292, 5336, 5418, 5438, 7316], 8⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨0, 261333336⟩, ⟨6007698, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk02_first : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk02_second : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk02_third : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk02_fourth : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263Chunk02_fifth : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0263 : List (SampleRow 5) :=
  w150D5Samples0263Chunk01 ++ w150D5Samples0263Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263_first {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_first, w150D5Samples0263Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263_second {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_second, w150D5Samples0263Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263_third {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_third, w150D5Samples0263Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_fourth, w150D5Samples0263Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0263_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_fifth, w150D5Samples0263Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0264Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5976, 6012, 6144, 7104, 7164], 9⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333320, 0⟩, ⟨28307694, 0⟩⟩⟩,
  ⟨⟨![4680, 4712, 4720, 4728, 6360], 7⟩, ⟨⟨125846130, 0⟩, ⟨496000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 500000004⟩, ⟨21796122, 0⟩⟩⟩,
  ⟨⟨![4644, 4708, 4716, 4724, 6408], 7⟩, ⟨⟨125846130, 0⟩, ⟨496000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 500000004⟩, ⟨21796122, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264Chunk01_first : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264Chunk01_second : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264Chunk01_third : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264Chunk01_fourth : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264Chunk01_fifth : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0264 : List (SampleRow 5) :=
  w150D5Samples0264Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264_first {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264_second {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264_third {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0264_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
