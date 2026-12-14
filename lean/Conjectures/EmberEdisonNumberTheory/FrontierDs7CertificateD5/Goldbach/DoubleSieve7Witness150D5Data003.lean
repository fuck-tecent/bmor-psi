import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data003 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0061Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4708, 4966, 5095, 6636, 7395], 8⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨24000036, 0⟩, ⟨30961524, 0⟩⟩⟩,
  ⟨⟨![4442, 4814, 5000, 7092, 7452], 8⟩, ⟨⟨13230738, 0⟩, ⟨0, 0⟩, ⟨0, 18615416⟩, ⟨26666702, 0⟩, ⟨37576908, 0⟩⟩⟩,
  ⟨⟨![4626, 4884, 5181, 6546, 7563], 8⟩, ⟨⟨4615354, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨16000036, 0⟩, ⟨21410242, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061Chunk01_first : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061Chunk01_second : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061Chunk01_third : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061Chunk01_fourth : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061Chunk01_fifth : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0061 : List (SampleRow 5) :=
  w150D5Samples0061Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061_first {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061_second {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061_third {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0061_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0062Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5958, 6510, 7014, 9612, 10506], 11⟩, ⟨⟨8615354, 0⟩, ⟨0, 0⟩, ⟨0, 9076954⟩, ⟨18666702, 0⟩, ⟨28025626, 0⟩⟩⟩,
  ⟨⟨![5031, 5556, 5802, 7230, 8781], 9⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 2307724⟩, ⟨8000036, 0⟩, ⟨11858960, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062Chunk01_first : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062Chunk01_second : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062Chunk01_third : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062Chunk01_fourth : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062Chunk01_fifth : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0062 : List (SampleRow 5) :=
  w150D5Samples0062Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062_first {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062_second {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062_third {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0062_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0063Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7878, 9135, 9429, 12792, 14766], 15⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨461508, 0⟩, ⟨10666702, 0⟩, ⟨18474344, 0⟩⟩⟩,
  ⟨⟨![4659, 4746, 5082, 6342, 7971], 8⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨7230738, 0⟩, ⟨36, 0⟩, ⟨2307678, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063Chunk01_first : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063Chunk01_second : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063Chunk01_third : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063Chunk01_fourth : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063Chunk01_fifth : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0063 : List (SampleRow 5) :=
  w150D5Samples0063Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063_first {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063_second {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063_third {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0063_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0064Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6256, 6349, 6721, 9180, 11094], 11⟩, ⟨⟨0, 615414⟩, ⟨0, 0⟩, ⟨9999970, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![5241, 6495, 6855, 9354, 11655], 11⟩, ⟨⟨11538430, 0⟩, ⟨0, 0⟩, ⟨7384584, 0⟩, ⟨20000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![2580, 2670, 2850, 4410, 5490], 5⟩, ⟨⟨9538430, 0⟩, ⟨0, 0⟩, ⟨19230738, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064Chunk01_first : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064Chunk01_second : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064Chunk01_third : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064Chunk01_fourth : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064Chunk01_fifth : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0064 : List (SampleRow 5) :=
  w150D5Samples0064Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064_first {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064_second {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064_third {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0064_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0065Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5457, 6144, 6594, 9354, 12051], 11⟩, ⟨⟨6923046, 0⟩, ⟨0, 0⟩, ⟨16923046, 0⟩, ⟨12000034, 0⟩, ⟨5717934, 0⟩⟩⟩,
  ⟨⟨![2565, 2655, 3210, 4410, 5160], 5⟩, ⟨⟨13538430, 0⟩, ⟨0, 0⟩, ⟨0, 4461570⟩, ⟨23333368, 0⟩, ⟨26423062, 0⟩⟩⟩,
  ⟨⟨![6459, 7419, 8265, 11064, 13593], 13⟩, ⟨⟨8923046, 0⟩, ⟨0, 0⟩, ⟨5076892, 0⟩, ⟨15333368, 0⟩, ⟨16871780, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065Chunk01_first : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065Chunk01_second : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065Chunk01_third : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065Chunk01_fourth : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065Chunk01_fifth : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0065 : List (SampleRow 5) :=
  w150D5Samples0065Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065_first {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065_second {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065_third {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0065_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0066Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8292, 8664, 9963, 13422, 17259], 16⟩, ⟨⟨4307662, 0⟩, ⟨0, 0⟩, ⟨14615354, 0⟩, ⟨7333368, 0⟩, ⟨7320498, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066Chunk01_first : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066Chunk01_second : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066Chunk01_third : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066Chunk01_fourth : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066Chunk01_fifth : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0066 : List (SampleRow 5) :=
  w150D5Samples0066Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066_first {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066_second {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066_third {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0066_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0067Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6309, 7200, 7470, 9936, 12285], 12⟩, ⟨⟨6307662, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨10666702, 0⟩, ⟨18474344, 0⟩⟩⟩,
  ⟨⟨![9435, 9762, 10248, 13980, 17775], 17⟩, ⟨⟨1692278, 0⟩, ⟨0, 0⟩, ⟨12307662, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067Chunk01_first : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067Chunk01_second : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067Chunk01_third : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067Chunk01_fourth : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067Chunk01_fifth : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0067 : List (SampleRow 5) :=
  w150D5Samples0067Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067_first {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067_second {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067_third {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0067_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0068Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4016, 4208, 4592, 7008, 8976], 8⟩, ⟨⟨6999966, 0⟩, ⟨0, 0⟩, ⟨16692276, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩,
  ⟨⟨![6780, 7728, 8472, 11724, 15696], 14⟩, ⟨⟨4384582, 0⟩, ⟨0, 0⟩, ⟨14384584, 0⟩, ⟨12000034, 0⟩, ⟨5717934, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068Chunk01_first : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068Chunk01_second : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068Chunk01_third : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068Chunk01_fourth : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068Chunk01_fifth : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0068 : List (SampleRow 5) :=
  w150D5Samples0068Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068_first {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068_second {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068_third {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0068_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0069Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7098, 7422, 8688, 11496, 15696], 14⟩, ⟨⟨1769198, 0⟩, ⟨0, 0⟩, ⟨12076892, 0⟩, ⟨7333368, 0⟩, ⟨7320498, 0⟩⟩⟩,
  ⟨⟨![4440, 4512, 4548, 6324, 8976], 8⟩, ⟨⟨0, 846186⟩, ⟨0, 0⟩, ⟨9769200, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069Chunk01_first : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069Chunk01_second : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069Chunk01_third : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069Chunk01_fourth : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069Chunk01_fifth : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0069 : List (SampleRow 5) :=
  w150D5Samples0069Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069_first {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069_second {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069_third {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0069_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0070Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7478, 7820, 8705, 12414, 17583], 15⟩, ⟨⟨2615354, 0⟩, ⟨0, 0⟩, ⟨12307660, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩,
  ⟨⟨![5682, 6012, 6894, 10488, 14124], 12⟩, ⟨⟨0, 12000032⟩, ⟨0, 16000000⟩, ⟨2153814, 0⟩, ⟨34000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070Chunk01_first : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070Chunk01_second : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070Chunk01_third : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070Chunk01_fourth : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070Chunk01_fifth : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0070 : List (SampleRow 5) :=
  w150D5Samples0070Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070_first {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070_second {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070_third {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0070_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0071Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3864, 3942, 4947, 6516, 9531], 8⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨10153814, 0⟩, ⟨16666700, 0⟩, ⟨17257248, 0⟩⟩⟩,
  ⟨⟨![2310, 2370, 3120, 4260, 5940], 5⟩, ⟨⟨0, 8000032⟩, ⟨0, 16000000⟩, ⟨0, 32⟩, ⟨34000034, 0⟩, ⟨17230324, 0⟩⟩⟩,
  ⟨⟨![7725, 8691, 9603, 13002, 18579], 16⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨9999968, 0⟩, ⟨12000034, 0⟩, ⟨5717934, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071Chunk01_first : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071Chunk01_second : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071Chunk01_third : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071Chunk01_fourth : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071Chunk01_fifth : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0071 : List (SampleRow 5) :=
  w150D5Samples0071Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071_first {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071_second {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071_third {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0071_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0072Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4239, 4563, 5667, 7260, 10671], 9⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨7846122, 0⟩, ⟨12000034, 0⟩, ⟨18859812, 0⟩⟩⟩,
  ⟨⟨![5571, 5811, 6825, 8874, 12519], 11⟩, ⟨⟨0, 2615414⟩, ⟨0, 0⟩, ⟨7692276, 0⟩, ⟨7333368, 0⟩, ⟨7320498, 0⟩⟩⟩,
  ⟨⟨![3813, 3957, 5187, 6432, 9411], 8⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨5538430, 0⟩, ⟨7333368, 0⟩, ⟨20462376, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk01_first : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk01_second : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk01_third : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk01_fourth : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk01_fifth : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0072Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2782, 2806, 2818, 3942, 5652], 5⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨5384584, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk02_first : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk02_second : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk02_third : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk02_fourth : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072Chunk02_fifth : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0072 : List (SampleRow 5) :=
  w150D5Samples0072Chunk01 ++ w150D5Samples0072Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072_first {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_first, w150D5Samples0072Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072_second {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_second, w150D5Samples0072Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072_third {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_third, w150D5Samples0072Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_fourth, w150D5Samples0072Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0072_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_fifth, w150D5Samples0072Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0073Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5450, 5792, 6218, 8814, 13326], 11⟩, ⟨⟨2615354, 0⟩, ⟨0, 0⟩, ⟨12307660, 0⟩, ⟨8666700, 0⟩, ⟨4115370, 0⟩⟩⟩,
  ⟨⟨![6696, 7026, 7551, 11832, 17295], 14⟩, ⟨⟨0, 12000032⟩, ⟨0, 16000000⟩, ⟨2153814, 0⟩, ⟨30000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073Chunk01_first : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073Chunk01_second : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073Chunk01_third : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073Chunk01_fourth : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073Chunk01_fifth : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0073 : List (SampleRow 5) :=
  w150D5Samples0073Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073_first {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073_second {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073_third {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0073_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0074Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4320, 4500, 5454, 7200, 10926], 9⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨10153814, 0⟩, ⟨8666700, 0⟩, ⟨17257248, 0⟩⟩⟩,
  ⟨⟨![4692, 4854, 5757, 8190, 12507], 10⟩, ⟨⟨0, 8000032⟩, ⟨0, 16000000⟩, ⟨0, 32⟩, ⟨30000034, 0⟩, ⟨17230324, 0⟩⟩⟩,
  ⟨⟨![2331, 2484, 2586, 4032, 6567], 5⟩, ⟨⟨0, 4000032⟩, ⟨0, 16000000⟩, ⟨0, 2153878⟩, ⟨30000034, 0⟩, ⟨30372202, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk01_first : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk01_second : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk01_third : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk01_fourth : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk01_fifth : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0074Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3276, 3843, 4053, 5586, 8442], 7⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨9999968, 0⟩, ⟨4000034, 0⟩, ⟨5717934, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk02_first : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk02_second : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk02_third : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk02_fourth : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074Chunk02_fifth : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0074 : List (SampleRow 5) :=
  w150D5Samples0074Chunk01 ++ w150D5Samples0074Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074_first {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_first, w150D5Samples0074Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074_second {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_second, w150D5Samples0074Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074_third {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_third, w150D5Samples0074Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_fourth, w150D5Samples0074Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0074_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_fifth, w150D5Samples0074Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0075Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3732, 4056, 4956, 6372, 9684], 8⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨7846122, 0⟩, ⟨4000034, 0⟩, ⟨18859812, 0⟩⟩⟩,
  ⟨⟨![3731, 3830, 4028, 6486, 10725], 8⟩, ⟨⟨0, 32⟩, ⟨0, 16000000⟩, ⟨0, 4307724⟩, ⟨30000034, 0⟩, ⟨43514080, 0⟩⟩⟩,
  ⟨⟨![2343, 2385, 3258, 3972, 6042], 5⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨5538430, 0⟩, ⟨0, 666632⟩, ⟨20462376, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk01_first : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk01_second : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk01_third : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk01_fourth : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk01_fifth : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0075Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3706, 3793, 3967, 6462, 10872], 8⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 23384642⟩, ⟨34000034, 0⟩, ⟨43514080, 0⟩⟩⟩,
  ⟨⟨![2306, 2345, 2423, 4008, 6918], 5⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 23384642⟩, ⟨34000034, 0⟩, ⟨43514080, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk02_first : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk02_second : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk02_third : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk02_fourth : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075Chunk02_fifth : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0075 : List (SampleRow 5) :=
  w150D5Samples0075Chunk01 ++ w150D5Samples0075Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075_first {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_first, w150D5Samples0075Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075_second {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_second, w150D5Samples0075Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075_third {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_third, w150D5Samples0075Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_fourth, w150D5Samples0075Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0075_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_fifth, w150D5Samples0075Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0076Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4884, 5460, 5748, 8136, 8172], 9⟩, ⟨⟨15538438, 0⟩, ⟨0, 0⟩, ⟨0, 16307718⟩, ⟨2666702, 0⟩, ⟨37576908, 0⟩⟩⟩,
  ⟨⟨![3840, 4800, 4992, 7248, 7920], 8⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![5100, 5676, 6408, 9060, 9756], 10⟩, ⟨⟨13538438, 0⟩, ⟨0, 0⟩, ⟨0, 4461564⟩, ⟨7333368, 0⟩, ⟨26423062, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076Chunk01_first : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076Chunk01_second : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076Chunk01_third : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076Chunk01_fourth : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076Chunk01_fifth : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0076 : List (SampleRow 5) :=
  w150D5Samples0076Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076_first {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076_second {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076_third {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0076_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0077Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4422, 5340, 5658, 8136, 8844], 9⟩, ⟨⟨8923054, 0⟩, ⟨0, 0⟩, ⟨5076898, 0⟩, ⟨7333368, 0⟩, ⟨16871780, 0⟩⟩⟩,
  ⟨⟨![4356, 4752, 4950, 7248, 7494], 8⟩, ⟨⟨15538438, 0⟩, ⟨0, 0⟩, ⟨0, 16307718⟩, ⟨2666702, 0⟩, ⟨37576908, 0⟩⟩⟩,
  ⟨⟨![4752, 5328, 5652, 8136, 8532], 9⟩, ⟨⟨10923054, 0⟩, ⟨0, 0⟩, ⟨0, 6769256⟩, ⟨2666702, 0⟩, ⟨28025626, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077Chunk01_first : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077Chunk01_second : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077Chunk01_third : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077Chunk01_fourth : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077Chunk01_fifth : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0077 : List (SampleRow 5) :=
  w150D5Samples0077Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077_first {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077_second {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077_third {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0077_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0078Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4632, 5442, 5466, 8124, 8736], 9⟩, ⟨⟨6307670, 0⟩, ⟨0, 0⟩, ⟨2769206, 0⟩, ⟨2666702, 0⟩, ⟨18474344, 0⟩⟩⟩,
  ⟨⟨![2800, 2806, 2818, 4512, 5064], 5⟩, ⟨⟨1692286, 0⟩, ⟨0, 0⟩, ⟨12307668, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![5304, 6090, 6678, 9960, 11568], 11⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk01_first : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk01_second : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk01_third : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk01_fourth : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk01_fifth : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0078Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4016, 4208, 4592, 7248, 8736], 8⟩, ⟨⟨9538438, 0⟩, ⟨0, 0⟩, ⟨19230744, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk02_first : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk02_second : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk02_third : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk02_fourth : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078Chunk02_fifth : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0078 : List (SampleRow 5) :=
  w150D5Samples0078Chunk01 ++ w150D5Samples0078Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078_first {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_first, w150D5Samples0078Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078_second {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_second, w150D5Samples0078Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078_third {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_third, w150D5Samples0078Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_fourth, w150D5Samples0078Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0078_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_fifth, w150D5Samples0078Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0079Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4428, 4752, 5328, 8136, 9756], 9⟩, ⟨⟨6923054, 0⟩, ⟨0, 0⟩, ⟨16923052, 0⟩, ⟨12000034, 0⟩, ⟨5717934, 0⟩⟩⟩,
  ⟨⟨![3984, 4176, 5088, 7248, 8304], 8⟩, ⟨⟨13538438, 0⟩, ⟨0, 0⟩, ⟨0, 4461564⟩, ⟨7333368, 0⟩, ⟨26423062, 0⟩⟩⟩,
  ⟨⟨![4974, 5328, 6222, 9036, 10440], 10⟩, ⟨⟨8923054, 0⟩, ⟨0, 0⟩, ⟨5076898, 0⟩, ⟨7333368, 0⟩, ⟨16871780, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079Chunk01_first : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079Chunk01_second : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079Chunk01_third : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079Chunk01_fourth : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079Chunk01_fifth : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0079 : List (SampleRow 5) :=
  w150D5Samples0079Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079_first {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079_second {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079_third {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0079_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0080Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4536, 4560, 5538, 8124, 9642], 9⟩, ⟨⟨4307670, 0⟩, ⟨0, 0⟩, ⟨14615360, 0⟩, ⟨7333368, 0⟩, ⟨7320498, 0⟩⟩⟩,
  ⟨⟨![2772, 2814, 2826, 4512, 5076], 5⟩, ⟨⟨6307670, 0⟩, ⟨0, 0⟩, ⟨2769206, 0⟩, ⟨2666702, 0⟩, ⟨18474344, 0⟩⟩⟩,
  ⟨⟨![3346, 3364, 3376, 5412, 6102], 6⟩, ⟨⟨1692286, 0⟩, ⟨0, 0⟩, ⟨12307668, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk01_first : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk01_second : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk01_third : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk01_fourth : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk01_fifth : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0080Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4336, 4630, 5218, 8136, 10080], 9⟩, ⟨⟨6999974, 0⟩, ⟨0, 0⟩, ⟨16692282, 0⟩, ⟨16666700, 0⟩, ⟨4961524, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk02_first : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk02_second : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk02_third : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk02_fourth : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080Chunk02_fifth : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0080 : List (SampleRow 5) :=
  w150D5Samples0080Chunk01 ++ w150D5Samples0080Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080_first {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_first, w150D5Samples0080Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080_second {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_second, w150D5Samples0080Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080_third {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_third, w150D5Samples0080Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_fourth, w150D5Samples0080Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0080_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_fifth, w150D5Samples0080Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0081Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4304, 4604, 5204, 8172, 10116], 9⟩, ⟨⟨3615358, 0⟩, ⟨0, 0⟩, ⟨17769204, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![3672, 4086, 4866, 7224, 8952], 8⟩, ⟨⟨4384590, 0⟩, ⟨0, 0⟩, ⟨14384590, 0⟩, ⟨12000034, 0⟩, ⟨6564088, 0⟩⟩⟩,
  ⟨⟨![2298, 2310, 3288, 4512, 5592], 5⟩, ⟨⟨1769206, 0⟩, ⟨0, 0⟩, ⟨12076898, 0⟩, ⟨7333368, 0⟩, ⟨8166652, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081Chunk01_first : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081Chunk01_second : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081Chunk01_third : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081Chunk01_fourth : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081Chunk01_fifth : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0081 : List (SampleRow 5) :=
  w150D5Samples0081Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081_first {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081_second {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081_third {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0081_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0082Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5688, 6012, 6660, 10872, 13968], 12⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![3732, 3858, 4110, 7248, 9852], 8⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨22000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![3127, 3229, 3348, 5897, 5999], 6⟩, ⟨⟨23384590, 0⟩, ⟨0, 0⟩, ⟨0, 9384642⟩, ⟨16666700, 0⟩, ⟨32769216, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk01_first : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk01_second : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk01_third : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk01_fourth : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk01_fifth : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0082Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2552, 2654, 2875, 4883, 5036], 5⟩, ⟨⟨18769206, 0⟩, ⟨0, 0⟩, ⟨153820, 0⟩, ⟨16666700, 0⟩, ⟨23217934, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk02_first : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk02_second : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk02_third : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk02_fourth : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082Chunk02_fifth : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0082 : List (SampleRow 5) :=
  w150D5Samples0082Chunk01 ++ w150D5Samples0082Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082_first {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_first, w150D5Samples0082Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082_second {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_second, w150D5Samples0082Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082_third {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_third, w150D5Samples0082Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_fourth, w150D5Samples0082Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0082_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_fifth, w150D5Samples0082Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0083Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2450, 2552, 2977, 4985, 5036], 5⟩, ⟨⟨14153822, 0⟩, ⟨0, 0⟩, ⟨9692282, 0⟩, ⟨16666700, 0⟩, ⟨13666652, 0⟩⟩⟩,
  ⟨⟨![2552, 2858, 2926, 4781, 4883], 5⟩, ⟨⟨20769206, 0⟩, ⟨0, 0⟩, ⟨0, 11692334⟩, ⟨12000034, 0⟩, ⟨34371780, 0⟩⟩⟩,
  ⟨⟨![2957, 3365, 3637, 5693, 5948], 6⟩, ⟨⟨16153822, 0⟩, ⟨0, 0⟩, ⟨0, 2153872⟩, ⟨12000034, 0⟩, ⟨24820498, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk01_first : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk01_second : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk01_third : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk01_fourth : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk01_fifth : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0083Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2855, 3263, 3739, 5795, 5948], 6⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![2382, 2943, 3045, 4662, 4968], 5⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![2654, 2858, 3028, 4679, 4781], 5⟩, ⟨⟨18153822, 0⟩, ⟨0, 0⟩, ⟨0, 14000026⟩, ⟨7333368, 0⟩, ⟨35974344, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk02_first : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk02_second : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk02_third : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk02_fourth : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083Chunk02_fifth : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0083 : List (SampleRow 5) :=
  w150D5Samples0083Chunk01 ++ w150D5Samples0083Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083_first {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_first, w150D5Samples0083Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083_second {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_second, w150D5Samples0083Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083_third {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_third, w150D5Samples0083Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_fourth, w150D5Samples0083Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0083_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_fifth, w150D5Samples0083Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0084Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3566, 3872, 4399, 6503, 6860], 7⟩, ⟨⟨13538438, 0⟩, ⟨0, 0⟩, ⟨0, 4461564⟩, ⟨7333368, 0⟩, ⟨26423062, 0⟩⟩⟩,
  ⟨⟨![3464, 3770, 4501, 6605, 6860], 7⟩, ⟨⟨8923054, 0⟩, ⟨0, 0⟩, ⟨5076898, 0⟩, ⟨7333368, 0⟩, ⟨16871780, 0⟩⟩⟩,
  ⟨⟨![2722, 2926, 3028, 4611, 4713], 5⟩, ⟨⟨15538438, 0⟩, ⟨0, 0⟩, ⟨0, 16307718⟩, ⟨2666702, 0⟩, ⟨37576908, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk01_first : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk01_second : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk01_third : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk01_fourth : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk01_fifth : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0084Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2569, 2671, 2722, 4934, 5104], 5⟩, ⟨⟨23384590, 0⟩, ⟨0, 0⟩, ⟨0, 9384642⟩, ⟨16666700, 0⟩, ⟨32769216, 0⟩⟩⟩,
  ⟨⟨![2518, 2620, 2671, 5036, 5155], 5⟩, ⟨⟨18307666, 0⟩, ⟨0, 0⟩, ⟨0, 10000028⟩, ⟨26000034, 0⟩, ⟨32742292, 0⟩⟩⟩,
  ⟨⟨![3008, 3110, 3467, 5795, 6220], 6⟩, ⟨⟨18769206, 0⟩, ⟨0, 0⟩, ⟨153820, 0⟩, ⟨16666700, 0⟩, ⟨23217934, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk02_first : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk02_second : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk02_third : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk02_fourth : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084Chunk02_fifth : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0084 : List (SampleRow 5) :=
  w150D5Samples0084Chunk01 ++ w150D5Samples0084Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084_first {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_first, w150D5Samples0084Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084_second {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_second, w150D5Samples0084Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084_third {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_third, w150D5Samples0084Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_fourth, w150D5Samples0084Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0084_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_fifth, w150D5Samples0084Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0085Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2906, 3008, 3365, 5948, 6373], 6⟩, ⟨⟨13692282, 0⟩, ⟨0, 0⟩, ⟨0, 461566⟩, ⟨26000034, 0⟩, ⟨23191010, 0⟩⟩⟩,
  ⟨⟨![2382, 2484, 3045, 4917, 5172], 5⟩, ⟨⟨14153822, 0⟩, ⟨0, 0⟩, ⟨9692282, 0⟩, ⟨16666700, 0⟩, ⟨13666652, 0⟩⟩⟩,
  ⟨⟨![2331, 2433, 2994, 4968, 5274], 5⟩, ⟨⟨9076898, 0⟩, ⟨0, 0⟩, ⟨9076896, 0⟩, ⟨26000034, 0⟩, ⟨13639728, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk01_first : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk01_second : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk01_third : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk01_fourth : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk01_fifth : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0085Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2450, 2654, 2858, 4730, 5308], 5⟩, ⟨⟨14153822, 0⟩, ⟨0, 0⟩, ⟨9692282, 0⟩, ⟨16666700, 0⟩, ⟨13666652, 0⟩⟩⟩,
  ⟨⟨![3311, 3566, 3872, 6860, 7591], 7⟩, ⟨⟨9076898, 0⟩, ⟨0, 0⟩, ⟨9076896, 0⟩, ⟨26000034, 0⟩, ⟨13639728, 0⟩⟩⟩,
  ⟨⟨![2433, 2637, 3045, 4713, 5172], 5⟩, ⟨⟨16153822, 0⟩, ⟨0, 0⟩, ⟨0, 2153872⟩, ⟨12000034, 0⟩, ⟨24820498, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk02_first : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk02_second : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk02_third : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk02_fourth : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk02_fifth : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0085Chunk03 : List (SampleRow 5) := [
  ⟨⟨![2331, 2535, 3147, 4815, 5172], 5⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk03_first : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk03_second : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk03_third : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk03_fourth : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085Chunk03_fifth : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0085 : List (SampleRow 5) :=
  w150D5Samples0085Chunk01 ++ w150D5Samples0085Chunk02 ++ w150D5Samples0085Chunk03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085_first {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_first, w150D5Samples0085Chunk02_first, w150D5Samples0085Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085_second {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_second, w150D5Samples0085Chunk02_second, w150D5Samples0085Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085_third {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_third, w150D5Samples0085Chunk02_third, w150D5Samples0085Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_fourth, w150D5Samples0085Chunk02_fourth, w150D5Samples0085Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0085_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_fifth, w150D5Samples0085Chunk02_fifth, w150D5Samples0085Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0086Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2838, 3297, 3603, 5574, 6288], 6⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![2518, 2620, 2824, 4628, 5410], 5⟩, ⟨⟨9538438, 0⟩, ⟨0, 0⟩, ⟨19230744, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩,
  ⟨⟨![3869, 4022, 4328, 7772, 8809], 8⟩, ⟨⟨4461514, 0⟩, ⟨0, 0⟩, ⟨18615358, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk01_first : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk01_second : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk01_third : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk01_fourth : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk01_fifth : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0086Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2484, 2586, 3147, 4611, 5172], 5⟩, ⟨⟨13538438, 0⟩, ⟨0, 0⟩, ⟨0, 4461564⟩, ⟨7333368, 0⟩, ⟨26423062, 0⟩⟩⟩,
  ⟨⟨![2382, 2484, 3249, 4713, 5172], 5⟩, ⟨⟨8923054, 0⟩, ⟨0, 0⟩, ⟨5076898, 0⟩, ⟨7333368, 0⟩, ⟨16871780, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk02_first : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk02_second : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk02_third : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk02_fourth : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086Chunk02_fifth : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0086 : List (SampleRow 5) :=
  w150D5Samples0086Chunk01 ++ w150D5Samples0086Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086_first {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_first, w150D5Samples0086Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086_second {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_second, w150D5Samples0086Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086_third {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_third, w150D5Samples0086Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_fourth, w150D5Samples0086Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0086_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_fifth, w150D5Samples0086Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0087Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5668, 5962, 6550, 11556, 13464], 12⟩, ⟨⟨3615358, 0⟩, ⟨0, 0⟩, ⟨17769204, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![5612, 5822, 6242, 11556, 13968], 12⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087Chunk01_first : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087Chunk01_second : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087Chunk01_third : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087Chunk01_fourth : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087Chunk01_fifth : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0087 : List (SampleRow 5) :=
  w150D5Samples0087Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087_first {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087_second {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087_third {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0087_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0088Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3694, 3763, 3901, 7704, 9738], 8⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨22000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![2450, 2552, 2603, 5172, 5223], 5⟩, ⟨⟨18307666, 0⟩, ⟨0, 0⟩, ⟨0, 10000028⟩, ⟨26000034, 0⟩, ⟨32742292, 0⟩⟩⟩,
  ⟨⟨![2382, 2484, 2637, 5172, 5325], 5⟩, ⟨⟨13692282, 0⟩, ⟨0, 0⟩, ⟨0, 461566⟩, ⟨26000034, 0⟩, ⟨23191010, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk01_first : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk01_second : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk01_third : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk01_fourth : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk01_fifth : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0088Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2331, 2433, 2790, 5172, 5274], 5⟩, ⟨⟨9076898, 0⟩, ⟨0, 0⟩, ⟨9076896, 0⟩, ⟨26000034, 0⟩, ⟨13639728, 0⟩⟩⟩,
  ⟨⟨![2331, 2484, 2586, 5172, 5427], 5⟩, ⟨⟨9076898, 0⟩, ⟨0, 0⟩, ⟨9076896, 0⟩, ⟨26000034, 0⟩, ⟨13639728, 0⟩⟩⟩,
  ⟨⟨![2365, 2416, 2518, 5172, 5529], 5⟩, ⟨⟨4461514, 0⟩, ⟨0, 0⟩, ⟨18615358, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk02_first : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk02_second : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk02_third : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk02_fourth : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088Chunk02_fifth : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0088 : List (SampleRow 5) :=
  w150D5Samples0088Chunk01 ++ w150D5Samples0088Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088_first {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_first, w150D5Samples0088Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088_second {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_second, w150D5Samples0088Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088_third {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_third, w150D5Samples0088Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_fourth, w150D5Samples0088Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0088_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_fifth, w150D5Samples0088Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
