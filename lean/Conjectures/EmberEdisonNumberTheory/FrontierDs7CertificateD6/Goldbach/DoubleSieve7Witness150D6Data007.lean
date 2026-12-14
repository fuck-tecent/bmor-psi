import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data007 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0181Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4934, 5036, 5291, 5546, 5818, 9375], 10⟩, ⟨⟨0, 83230868⟩, ⟨0, 192000000⟩, ⟨0, 4769326⟩, ⟨171333440, 0⟩, ⟨65010188, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk01_first : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk01_second : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk01_third : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk01_fourth : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk01_fifth : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0181Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2974, 3076, 3127, 3416, 3484, 5523], 6⟩, ⟨⟨0, 82769328⟩, ⟨0, 192000000⟩, ⟨5384520, 0⟩, ⟨162000106, 0⟩, ⟨55485830, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk02_first : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk02_second : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk02_third : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk02_fourth : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk02_fifth : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0181Chunk03 : List (SampleRow 6) := [
  ⟨⟨![5710, 5880, 5982, 6577, 7121, 11930], 12⟩, ⟨⟨0, 65307798⟩, ⟨0, 144000000⟩, ⟨0, 19025734⟩, ⟨204666776, 0⟩, ⟨80287108, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk03_first : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk03_second : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk03_third : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk03_fourth : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181Chunk03_fifth : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0181 : List (SampleRow 6) :=
  w150D6Samples0181Chunk01 ++ w150D6Samples0181Chunk02 ++ w150D6Samples0181Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181_first {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_first, w150D6Samples0181Chunk02_first, w150D6Samples0181Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181_second {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_second, w150D6Samples0181Chunk02_second, w150D6Samples0181Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181_third {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_third, w150D6Samples0181Chunk02_third, w150D6Samples0181Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_fourth, w150D6Samples0181Chunk02_fourth, w150D6Samples0181Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0181_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_fifth, w150D6Samples0181Chunk02_fifth, w150D6Samples0181Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0182Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5288, 5339, 5441, 6104, 6478, 10950], 11⟩, ⟨⟨0, 65769338⟩, ⟨0, 144000000⟩, ⟨0, 29179580⟩, ⟨214000110, 0⟩, ⟨89811466, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk01_first : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk01_second : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk01_third : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk01_fourth : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk01_fifth : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0182Chunk02 : List (SampleRow 6) := [
  ⟨⟨![6707, 6826, 7013, 7557, 8373, 13924], 14⟩, ⟨⟨0, 64846258⟩, ⟨0, 144000000⟩, ⟨0, 8871888⟩, ⟨195333442, 0⟩, ⟨70762750, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk02_first : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk02_second : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk02_third : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk02_fourth : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182Chunk02_fifth : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0182 : List (SampleRow 6) :=
  w150D6Samples0182Chunk01 ++ w150D6Samples0182Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182_first {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_first, w150D6Samples0182Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182_second {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_second, w150D6Samples0182Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182_third {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_third, w150D6Samples0182Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_fourth, w150D6Samples0182Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0182_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_fifth, w150D6Samples0182Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0183Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7248, 7367, 7452, 7996, 9050, 14887], 15⟩, ⟨⟨0, 64384718⟩, ⟨0, 144000000⟩, ⟨1281958, 0⟩, ⟨186000108, 0⟩, ⟨61238392, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk01_first : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk01_second : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk01_third : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk01_fourth : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk01_fifth : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0183Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2770, 2821, 2923, 3501, 3603, 5982], 6⟩, ⟨⟨0, 46000108⟩, ⟨0, 96000000⟩, ⟨0, 2820604⟩, ⟨210000110, 0⟩, ⟨66990954, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk02_first : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk02_second : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk02_third : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk02_fourth : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk02_fifth : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0183Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4764, 4934, 5342, 5546, 5920, 9494], 10⟩, ⟨⟨0, 92000100⟩, ⟨0, 192000000⟩, ⟨0, 32000094⟩, ⟨176000110, 0⟩, ⟨88866596, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk03_first : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk03_second : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk03_third : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk03_fourth : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183Chunk03_fifth : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0183 : List (SampleRow 6) :=
  w150D6Samples0183Chunk01 ++ w150D6Samples0183Chunk02 ++ w150D6Samples0183Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183_first {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_first, w150D6Samples0183Chunk02_first, w150D6Samples0183Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183_second {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_second, w150D6Samples0183Chunk02_second, w150D6Samples0183Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183_third {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_third, w150D6Samples0183Chunk02_third, w150D6Samples0183Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_fourth, w150D6Samples0183Chunk02_fourth, w150D6Samples0183Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0183_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_fifth, w150D6Samples0183Chunk02_fifth, w150D6Samples0183Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0184Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4798, 4866, 5308, 5512, 5954, 9562], 10⟩, ⟨⟨0, 92461640⟩, ⟨0, 192000000⟩, ⟨0, 42153940⟩, ⟨185333444, 0⟩, ⟨98390954, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk01_first : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk01_second : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk01_third : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk01_fourth : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk01_fifth : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0184Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4815, 4917, 5376, 5580, 5886, 9426], 10⟩, ⟨⟨0, 91538560⟩, ⟨0, 192000000⟩, ⟨0, 21846248⟩, ⟨166666776, 0⟩, ⟨79342238, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk02_first : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk02_second : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk02_third : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk02_fourth : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk02_fifth : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0184Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4832, 5002, 5308, 5512, 5954, 9392], 10⟩, ⟨⟨0, 91538560⟩, ⟨0, 192000000⟩, ⟨0, 21846248⟩, ⟨166666776, 0⟩, ⟨79342238, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk03_first : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk03_second : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk03_third : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk03_fourth : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184Chunk03_fifth : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0184 : List (SampleRow 6) :=
  w150D6Samples0184Chunk01 ++ w150D6Samples0184Chunk02 ++ w150D6Samples0184Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184_first {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_first, w150D6Samples0184Chunk02_first, w150D6Samples0184Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184_second {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_second, w150D6Samples0184Chunk02_second, w150D6Samples0184Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184_third {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_third, w150D6Samples0184Chunk02_third, w150D6Samples0184Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_fourth, w150D6Samples0184Chunk02_fourth, w150D6Samples0184Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0184_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_fifth, w150D6Samples0184Chunk02_fifth, w150D6Samples0184Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0185Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5373, 5441, 5781, 5985, 6597, 10423], 11⟩, ⟨⟨0, 92000100⟩, ⟨0, 192000000⟩, ⟨0, 32000094⟩, ⟨176000110, 0⟩, ⟨88866596, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk01_first : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk01_second : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk01_third : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk01_fourth : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk01_fifth : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0185Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4883, 4985, 5342, 5546, 5920, 9324], 10⟩, ⟨⟨0, 91077020⟩, ⟨0, 192000000⟩, ⟨0, 11692402⟩, ⟨157333442, 0⟩, ⟨69817880, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk02_first : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk02_second : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk02_third : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk02_fourth : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk02_fifth : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0185Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4645, 4764, 5104, 5410, 6209, 9868], 10⟩, ⟨⟨0, 72692410⟩, ⟨0, 144000000⟩, ⟨0, 15794964⟩, ⟨181333444, 0⟩, ⟨75570442, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk03_first : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk03_second : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk03_third : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk03_fourth : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185Chunk03_fifth : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0185 : List (SampleRow 6) :=
  w150D6Samples0185Chunk01 ++ w150D6Samples0185Chunk02 ++ w150D6Samples0185Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185_first {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_first, w150D6Samples0185Chunk02_first, w150D6Samples0185Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185_second {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_second, w150D6Samples0185Chunk02_second, w150D6Samples0185Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185_third {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_third, w150D6Samples0185Chunk02_third, w150D6Samples0185Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_fourth, w150D6Samples0185Chunk02_fourth, w150D6Samples0185Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0185_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_fifth, w150D6Samples0185Chunk02_fifth, w150D6Samples0185Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0186Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5186, 5305, 5543, 5849, 6886, 10831], 11⟩, ⟨⟨0, 72230870⟩, ⟨0, 144000000⟩, ⟨0, 5641118⟩, ⟨172000110, 0⟩, ⟨66046084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk01_first : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk01_second : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk01_third : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk01_fourth : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk01_fifth : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0186Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2787, 2889, 3280, 3484, 3586, 5574], 6⟩, ⟨⟨0, 99384712⟩, ⟨0, 192000000⟩, ⟨0, 28769324⟩, ⟨152666778, 0⟩, ⟨84149930, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk02_first : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk02_second : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk02_third : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk02_fourth : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk02_fifth : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0186Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2804, 3042, 3144, 3348, 3722, 5540], 6⟩, ⟨⟨0, 99384712⟩, ⟨0, 192000000⟩, ⟨0, 28769324⟩, ⟨152666778, 0⟩, ⟨84149930, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk03_first : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk03_second : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk03_third : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk03_fourth : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186Chunk03_fifth : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0186 : List (SampleRow 6) :=
  w150D6Samples0186Chunk01 ++ w150D6Samples0186Chunk02 ++ w150D6Samples0186Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186_first {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_first, w150D6Samples0186Chunk02_first, w150D6Samples0186Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186_second {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_second, w150D6Samples0186Chunk02_second, w150D6Samples0186Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186_third {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_third, w150D6Samples0186Chunk02_third, w150D6Samples0186Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_fourth, w150D6Samples0186Chunk02_fourth, w150D6Samples0186Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0186_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_fifth, w150D6Samples0186Chunk02_fifth, w150D6Samples0186Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0187Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2855, 2991, 3093, 3297, 3773, 5591], 6⟩, ⟨⟨0, 99846252⟩, ⟨0, 192000000⟩, ⟨0, 38923170⟩, ⟨162000112, 0⟩, ⟨93674288, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk01_first : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk01_second : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk01_third : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk01_fourth : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk01_fifth : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0187Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4645, 4866, 5019, 5325, 6396, 9749], 10⟩, ⟨⟨0, 80077022⟩, ⟨0, 144000000⟩, ⟨0, 12564194⟩, ⟨158000112, 0⟩, ⟨70853776, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk02_first : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk02_second : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk02_third : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk02_fourth : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk02_fifth : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0187Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2906, 2974, 3076, 3280, 3841, 5523], 6⟩, ⟨⟨0, 107692404⟩, ⟨0, 192000000⟩, ⟨0, 45846246⟩, ⟨148000114, 0⟩, ⟨98481980, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk03_first : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk03_second : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk03_third : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk03_fourth : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187Chunk03_fifth : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0187 : List (SampleRow 6) :=
  w150D6Samples0187Chunk01 ++ w150D6Samples0187Chunk02 ++ w150D6Samples0187Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187_first {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_first, w150D6Samples0187Chunk02_first, w150D6Samples0187Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187_second {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_second, w150D6Samples0187Chunk02_second, w150D6Samples0187Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187_third {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_third, w150D6Samples0187Chunk02_third, w150D6Samples0187Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_fourth, w150D6Samples0187Chunk02_fourth, w150D6Samples0187Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0187_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_fifth, w150D6Samples0187Chunk02_fifth, w150D6Samples0187Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0188Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5203, 5305, 5458, 5764, 7175, 10695], 11⟩, ⟨⟨0, 87923174⟩, ⟨0, 144000000⟩, ⟨0, 19487270⟩, ⟨144000114, 0⟩, ⟨75661468, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk01_first : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk01_second : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk01_third : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk01_fourth : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk01_fifth : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0188Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3226, 3600, 3702, 3753, 3787, 7132], 7⟩, ⟨⟨0, 77230876⟩, ⟨0, 192000000⟩, ⟨0, 38461634⟩, ⟨222666774, 0⟩, ⟨98299928, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk02_first : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk02_second : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk02_third : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk02_fourth : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk02_fifth : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0188Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2821, 3042, 3144, 3195, 3280, 6118], 6⟩, ⟨⟨0, 77692416⟩, ⟨0, 192000000⟩, ⟨0, 48615480⟩, ⟨232000108, 0⟩, ⟨107824286, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk03_first : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk03_second : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk03_third : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk03_fourth : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188Chunk03_fifth : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0188 : List (SampleRow 6) :=
  w150D6Samples0188Chunk01 ++ w150D6Samples0188Chunk02 ++ w150D6Samples0188Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188_first {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_first, w150D6Samples0188Chunk02_first, w150D6Samples0188Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188_second {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_second, w150D6Samples0188Chunk02_second, w150D6Samples0188Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188_third {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_third, w150D6Samples0188Chunk02_third, w150D6Samples0188Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_fourth, w150D6Samples0188Chunk02_fourth, w150D6Samples0188Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0188_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_fifth, w150D6Samples0188Chunk02_fifth, w150D6Samples0188Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0189Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5863, 6016, 6118, 6424, 6475, 12304], 12⟩, ⟨⟨0, 78153956⟩, ⟨0, 192000000⟩, ⟨0, 58769326⟩, ⟨241333442, 0⟩, ⟨117348644, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk01_first : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk01_second : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk01_third : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk01_fourth : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk01_fifth : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0189Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5407, 5458, 5560, 5934, 5985, 11256], 11⟩, ⟨⟨0, 77692416⟩, ⟨0, 192000000⟩, ⟨0, 48615480⟩, ⟨232000108, 0⟩, ⟨107824286, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk02_first : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk02_second : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk02_third : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk02_fourth : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk02_fifth : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0189Chunk03 : List (SampleRow 6) := [
  ⟨⟨![6404, 6506, 6659, 6914, 6965, 13352], 13⟩, ⟨⟨0, 78615496⟩, ⟨0, 192000000⟩, ⟨0, 68923172⟩, ⟨250666776, 0⟩, ⟨126873002, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk03_first : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk03_second : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk03_third : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk03_fourth : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189Chunk03_fifth : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0189 : List (SampleRow 6) :=
  w150D6Samples0189Chunk01 ++ w150D6Samples0189Chunk02 ++ w150D6Samples0189Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189_first {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_first, w150D6Samples0189Chunk02_first, w150D6Samples0189Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189_second {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_second, w150D6Samples0189Chunk02_second, w150D6Samples0189Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189_third {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_third, w150D6Samples0189Chunk02_third, w150D6Samples0189Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_fourth, w150D6Samples0189Chunk02_fourth, w150D6Samples0189Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0189_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_fifth, w150D6Samples0189Chunk02_fifth, w150D6Samples0189Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0190Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9041, 9143, 9194, 9449, 9500, 18473], 18⟩, ⟨⟨0, 79077036⟩, ⟨0, 192000000⟩, ⟨0, 79077018⟩, ⟨260000110, 0⟩, ⟨136397360, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk01_first : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk01_second : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk01_third : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk01_fourth : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk01_fifth : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0190Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3243, 3481, 3583, 3634, 4025, 7234], 7⟩, ⟨⟨0, 57923186⟩, ⟨0, 144000000⟩, ⟨0, 22256504⟩, ⟨228000108, 0⟩, ⟨85003774, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk02_first : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk02_second : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk02_third : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk02_fourth : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk02_fifth : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0190Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4815, 4934, 5036, 5291, 5546, 10378], 10⟩, ⟨⟨0, 58384726⟩, ⟨0, 144000000⟩, ⟨0, 32410350⟩, ⟨237333442, 0⟩, ⟨94528132, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk03_first : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk03_second : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk03_third : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk03_fourth : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190Chunk03_fifth : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0190 : List (SampleRow 6) :=
  w150D6Samples0190Chunk01 ++ w150D6Samples0190Chunk02 ++ w150D6Samples0190Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190_first {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_first, w150D6Samples0190Chunk02_first, w150D6Samples0190Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190_second {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_second, w150D6Samples0190Chunk02_second, w150D6Samples0190Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190_third {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_third, w150D6Samples0190Chunk02_third, w150D6Samples0190Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_fourth, w150D6Samples0190Chunk02_fourth, w150D6Samples0190Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0190_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_fifth, w150D6Samples0190Chunk02_fifth, w150D6Samples0190Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0191Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2821, 2923, 3025, 3110, 3535, 6186], 6⟩, ⟨⟨0, 57461646⟩, ⟨0, 144000000⟩, ⟨0, 12102658⟩, ⟨218666774, 0⟩, ⟨75479416, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk01_first : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk01_second : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk01_third : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk01_fourth : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk01_fifth : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0191Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5339, 5390, 5492, 5849, 6172, 11358], 11⟩, ⟨⟨0, 57923186⟩, ⟨0, 144000000⟩, ⟨0, 22256504⟩, ⟨228000108, 0⟩, ⟨85003774, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk02_first : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk02_second : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk02_third : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk02_fourth : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk02_fifth : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0191Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4849, 4917, 5053, 5257, 5512, 10412], 10⟩, ⟨⟨0, 58846266⟩, ⟨0, 144000000⟩, ⟨0, 42564196⟩, ⟨246666776, 0⟩, ⟨104052490, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk03_first : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk03_second : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk03_third : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk03_fourth : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191Chunk03_fifth : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0191 : List (SampleRow 6) :=
  w150D6Samples0191Chunk01 ++ w150D6Samples0191Chunk02 ++ w150D6Samples0191Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191_first {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_first, w150D6Samples0191Chunk02_first, w150D6Samples0191Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191_second {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_second, w150D6Samples0191Chunk02_second, w150D6Samples0191Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191_third {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_third, w150D6Samples0191Chunk02_third, w150D6Samples0191Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_fourth, w150D6Samples0191Chunk02_fourth, w150D6Samples0191Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0191_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_fifth, w150D6Samples0191Chunk02_fifth, w150D6Samples0191Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0192Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3328, 3379, 3532, 3566, 4195, 7200], 7⟩, ⟨⟨0, 57000106⟩, ⟨0, 144000000⟩, ⟨0, 1948812⟩, ⟨209333440, 0⟩, ⟨65955058, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk01_first : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk01_second : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk01_third : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk01_fourth : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk01_fifth : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0192Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4900, 4968, 5002, 5206, 5461, 10463], 10⟩, ⟨⟨0, 59307806⟩, ⟨0, 144000000⟩, ⟨0, 52718042⟩, ⟨256000110, 0⟩, ⟨113576848, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk02_first : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk02_second : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk02_third : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk02_fourth : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk02_fifth : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0192Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3362, 3413, 3464, 3498, 4263, 7200], 7⟩, ⟨⟨0, 56538566⟩, ⟨0, 144000000⟩, ⟨8205034, 0⟩, ⟨200000106, 0⟩, ⟨56430700, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk03_first : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk03_second : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk03_third : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk03_fourth : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk03_fifth : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0192Chunk04 : List (SampleRow 6) := [
  ⟨⟨![4764, 4883, 4985, 5342, 5546, 10480], 10⟩, ⟨⟨0, 38615496⟩, ⟨0, 96000000⟩, ⟨0, 6051374⟩, ⟨233333442, 0⟩, ⟨71707620, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk04_first : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk04_second : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk04_third : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk04_fourth : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192Chunk04_fifth : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0192 : List (SampleRow 6) :=
  w150D6Samples0192Chunk01 ++ w150D6Samples0192Chunk02 ++ w150D6Samples0192Chunk03 ++ w150D6Samples0192Chunk04

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192_first {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_first, w150D6Samples0192Chunk02_first, w150D6Samples0192Chunk03_first, w150D6Samples0192Chunk04_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192_second {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_second, w150D6Samples0192Chunk02_second, w150D6Samples0192Chunk03_second, w150D6Samples0192Chunk04_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192_third {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_third, w150D6Samples0192Chunk02_third, w150D6Samples0192Chunk03_third, w150D6Samples0192Chunk04_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_fourth, w150D6Samples0192Chunk02_fourth, w150D6Samples0192Chunk03_fourth, w150D6Samples0192Chunk04_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0192_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_fifth, w150D6Samples0192Chunk02_fifth, w150D6Samples0192Chunk03_fifth, w150D6Samples0192Chunk04_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0193Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4798, 4849, 4951, 5376, 5580, 10446], 10⟩, ⟨⟨0, 38153956⟩, ⟨0, 96000000⟩, ⟨4102472, 0⟩, ⟨224000108, 0⟩, ⟨62183262, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk01_first : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk01_second : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk01_third : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk01_fourth : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk01_fifth : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0193Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4798, 4866, 5002, 5308, 5512, 10514], 10⟩, ⟨⟨0, 39077036⟩, ⟨0, 96000000⟩, ⟨0, 16205220⟩, ⟨242666776, 0⟩, ⟨81231978, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk02_first : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk02_second : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk02_third : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk02_fourth : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk02_fifth : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0193Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4849, 4917, 4951, 5257, 5461, 10565], 10⟩, ⟨⟨0, 39538576⟩, ⟨0, 96000000⟩, ⟨0, 26359066⟩, ⟨252000110, 0⟩, ⟨90756336, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk03_first : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk03_second : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk03_third : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk03_fourth : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk03_fifth : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0193Chunk04 : List (SampleRow 6) := [
  ⟨⟨![2770, 2872, 2974, 3161, 3637, 6186], 6⟩, ⟨⟨0, 65307798⟩, ⟨0, 144000000⟩, ⟨0, 19025734⟩, ⟨204666776, 0⟩, ⟨80287108, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk04_first : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk04_second : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk04_third : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk04_fourth : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193Chunk04_fifth : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0193 : List (SampleRow 6) :=
  w150D6Samples0193Chunk01 ++ w150D6Samples0193Chunk02 ++ w150D6Samples0193Chunk03 ++ w150D6Samples0193Chunk04

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193_first {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_first, w150D6Samples0193Chunk02_first, w150D6Samples0193Chunk03_first, w150D6Samples0193Chunk04_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193_second {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_second, w150D6Samples0193Chunk02_second, w150D6Samples0193Chunk03_second, w150D6Samples0193Chunk04_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193_third {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_third, w150D6Samples0193Chunk02_third, w150D6Samples0193Chunk03_third, w150D6Samples0193Chunk04_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_fourth, w150D6Samples0193Chunk02_fourth, w150D6Samples0193Chunk03_fourth, w150D6Samples0193Chunk04_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0193_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_fifth, w150D6Samples0193Chunk02_fifth, w150D6Samples0193Chunk03_fifth, w150D6Samples0193Chunk04_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0194Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2804, 2855, 2957, 3212, 3586, 6186], 6⟩, ⟨⟨0, 65769338⟩, ⟨0, 144000000⟩, ⟨0, 29179580⟩, ⟨214000110, 0⟩, ⟨89811466, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk01_first : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk01_second : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk01_third : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk01_fourth : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk01_fifth : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0194Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3277, 3328, 3481, 3617, 4297, 7200], 7⟩, ⟨⟨0, 64846258⟩, ⟨0, 144000000⟩, ⟨0, 8871888⟩, ⟨195333442, 0⟩, ⟨70762750, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk02_first : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk02_second : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk02_third : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk02_fourth : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk02_fifth : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0194Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3311, 3362, 3413, 3549, 4365, 7200], 7⟩, ⟨⟨0, 64384718⟩, ⟨0, 144000000⟩, ⟨1281958, 0⟩, ⟨186000108, 0⟩, ⟨61238392, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk03_first : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk03_second : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk03_third : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk03_fourth : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194Chunk03_fifth : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0194 : List (SampleRow 6) :=
  w150D6Samples0194Chunk01 ++ w150D6Samples0194Chunk02 ++ w150D6Samples0194Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194_first {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_first, w150D6Samples0194Chunk02_first, w150D6Samples0194Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194_second {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_second, w150D6Samples0194Chunk02_second, w150D6Samples0194Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194_third {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_third, w150D6Samples0194Chunk02_third, w150D6Samples0194Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_fourth, w150D6Samples0194Chunk02_fourth, w150D6Samples0194Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0194_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_fifth, w150D6Samples0194Chunk02_fifth, w150D6Samples0194Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0195Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3226, 3277, 3379, 3855, 4161, 7302], 7⟩, ⟨⟨0, 46000108⟩, ⟨0, 96000000⟩, ⟨0, 2820604⟩, ⟨210000110, 0⟩, ⟨66990954, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk01_first : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk01_second : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk01_third : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk01_fourth : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk01_fifth : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0195Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2770, 2838, 3042, 3144, 3348, 6458], 6⟩, ⟨⟨0, 19307806⟩, ⟨0, 48000000⟩, ⟨10153756, 0⟩, ⟨238666776, 0⟩, ⟨58411466, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk02_first : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk02_second : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk02_third : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk02_fourth : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk02_fifth : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0195Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2821, 2889, 2991, 3093, 3297, 6509], 6⟩, ⟨⟨0, 19769346⟩, ⟨0, 48000000⟩, ⟨0, 90⟩, ⟨248000110, 0⟩, ⟨67935824, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk03_first : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk03_second : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk03_third : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk03_fourth : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195Chunk03_fifth : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0195 : List (SampleRow 6) :=
  w150D6Samples0195Chunk01 ++ w150D6Samples0195Chunk02 ++ w150D6Samples0195Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195_first {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_first, w150D6Samples0195Chunk02_first, w150D6Samples0195Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195_second {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_second, w150D6Samples0195Chunk02_second, w150D6Samples0195Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195_third {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_third, w150D6Samples0195Chunk02_third, w150D6Samples0195Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_fourth, w150D6Samples0195Chunk02_fourth, w150D6Samples0195Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0195_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_fifth, w150D6Samples0195Chunk02_fifth, w150D6Samples0195Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0196Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3243, 3294, 3498, 3600, 4365, 7200], 7⟩, ⟨⟨0, 72692410⟩, ⟨0, 144000000⟩, ⟨0, 15794964⟩, ⟨181333444, 0⟩, ⟨75570442, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk01_first : w150D6Samples0196Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk01_second : w150D6Samples0196Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk01_third : w150D6Samples0196Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk01_fourth : w150D6Samples0196Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk01_fifth : w150D6Samples0196Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0196Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3277, 3328, 3430, 3532, 4433, 7200], 7⟩, ⟨⟨0, 72230870⟩, ⟨0, 144000000⟩, ⟨0, 5641118⟩, ⟨172000110, 0⟩, ⟨66046084, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk02_first : w150D6Samples0196Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk02_second : w150D6Samples0196Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk02_third : w150D6Samples0196Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk02_fourth : w150D6Samples0196Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk02_fifth : w150D6Samples0196Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0196Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2787, 2906, 2974, 3076, 3280, 6577], 6⟩, ⟨⟨0, 116⟩, ⟨0, 0⟩, ⟨26358886, 0⟩, ⟨244000110, 0⟩, ⟨45115312, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk03_first : w150D6Samples0196Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk03_second : w150D6Samples0196Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk03_third : w150D6Samples0196Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk03_fourth : w150D6Samples0196Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk03_fifth : w150D6Samples0196Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0196Chunk04 : List (SampleRow 6) := [
  ⟨⟨![2770, 2855, 2906, 3008, 3875, 6186], 6⟩, ⟨⟨0, 80077022⟩, ⟨0, 144000000⟩, ⟨0, 12564194⟩, ⟨158000112, 0⟩, ⟨70853776, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk04_first : w150D6Samples0196Chunk04.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk04_second : w150D6Samples0196Chunk04.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk04_third : w150D6Samples0196Chunk04.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk04_fourth : w150D6Samples0196Chunk04.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196Chunk04_fifth : w150D6Samples0196Chunk04.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0196 : List (SampleRow 6) :=
  w150D6Samples0196Chunk01 ++ w150D6Samples0196Chunk02 ++ w150D6Samples0196Chunk03 ++ w150D6Samples0196Chunk04

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196_first {row : SampleRow 6} (h : row ∈ w150D6Samples0196) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0196.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0196, List.all_append, Bool.and_self,
      w150D6Samples0196Chunk01_first, w150D6Samples0196Chunk02_first, w150D6Samples0196Chunk03_first, w150D6Samples0196Chunk04_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196_second {row : SampleRow 6} (h : row ∈ w150D6Samples0196) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0196.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0196, List.all_append, Bool.and_self,
      w150D6Samples0196Chunk01_second, w150D6Samples0196Chunk02_second, w150D6Samples0196Chunk03_second, w150D6Samples0196Chunk04_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196_third {row : SampleRow 6} (h : row ∈ w150D6Samples0196) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0196.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0196, List.all_append, Bool.and_self,
      w150D6Samples0196Chunk01_third, w150D6Samples0196Chunk02_third, w150D6Samples0196Chunk03_third, w150D6Samples0196Chunk04_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0196) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0196.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0196, List.all_append, Bool.and_self,
      w150D6Samples0196Chunk01_fourth, w150D6Samples0196Chunk02_fourth, w150D6Samples0196Chunk03_fourth, w150D6Samples0196Chunk04_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0196_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0196) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0196.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0196, List.all_append, Bool.and_self,
      w150D6Samples0196Chunk01_fifth, w150D6Samples0196Chunk02_fifth, w150D6Samples0196Chunk03_fifth, w150D6Samples0196Chunk04_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0197Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4815, 4866, 4934, 5036, 5240, 11109], 10⟩, ⟨⟨19769114, 0⟩, ⟨48000000, 0⟩, ⟨52717862, 0⟩, ⟨240000110, 0⟩, ⟨22294800, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk01_first : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk01_second : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk01_third : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk01_fourth : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk01_fifth : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0197Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3277, 3311, 3362, 3464, 4586, 7200], 7⟩, ⟨⟨0, 87923174⟩, ⟨0, 144000000⟩, ⟨0, 19487270⟩, ⟨144000114, 0⟩, ⟨75661468, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk02_first : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk02_second : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk02_third : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk02_fourth : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk02_fifth : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0197Chunk03 : List (SampleRow 6) := [
  ⟨⟨![8604, 8703, 8835, 9033, 9429, 20196], 18⟩, ⟨⟨17230650, 0⟩, ⟨48000000, 0⟩, ⟨50179400, 0⟩, ⟨240000110, 0⟩, ⟨22294800, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk03_first : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk03_second : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk03_third : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk03_fourth : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197Chunk03_fifth : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0197 : List (SampleRow 6) :=
  w150D6Samples0197Chunk01 ++ w150D6Samples0197Chunk02 ++ w150D6Samples0197Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197_first {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_first, w150D6Samples0197Chunk02_first, w150D6Samples0197Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197_second {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_second, w150D6Samples0197Chunk02_second, w150D6Samples0197Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197_third {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_third, w150D6Samples0197Chunk02_third, w150D6Samples0197Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_fourth, w150D6Samples0197Chunk02_fourth, w150D6Samples0197Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0197_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_fifth, w150D6Samples0197Chunk02_fifth, w150D6Samples0197Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0198Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6600, 6678, 6782, 6938, 7250, 16152], 14⟩, ⟨⟨12846038, 0⟩, ⟨48000000, 0⟩, ⟨45794786, 0⟩, ⟨240000110, 0⟩, ⟨22294800, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk01_first : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk01_second : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk01_third : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk01_fourth : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk01_fifth : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0198Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2760, 2790, 2830, 2890, 3010, 7320], 6⟩, ⟨⟨12846038, 0⟩, ⟨48000000, 0⟩, ⟨45794786, 0⟩, ⟨228000110, 0⟩, ⟨22294800, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk02_first : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk02_second : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk02_third : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk02_fourth : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198Chunk02_fifth : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0198 : List (SampleRow 6) :=
  w150D6Samples0198Chunk01 ++ w150D6Samples0198Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198_first {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_first, w150D6Samples0198Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198_second {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_second, w150D6Samples0198Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198_third {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_third, w150D6Samples0198Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_fourth, w150D6Samples0198Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0198_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_fifth, w150D6Samples0198Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0199Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6948, 8406, 9162, 9540, 9936, 10008], 15⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 96307792⟩, ⟨80000048, 0⟩, ⟨106649526, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199Chunk01_first : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199Chunk01_second : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199Chunk01_third : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199Chunk01_fourth : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199Chunk01_fifth : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Samples0199 : List (SampleRow 6) :=
  w150D6Samples0199Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199_first {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199_second {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199_third {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Samples0199_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
