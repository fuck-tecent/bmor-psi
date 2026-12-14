import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data007 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0179Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6705, 7515, 8552, 9872, 10556], 12⟩, ⟨⟨4615350, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨45333368, 0⟩, ⟨16641018, 0⟩⟩⟩,
  ⟨⟨![8373, 9831, 11712, 13622, 14062], 16⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨37333368, 0⟩, ⟨4974352, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179Chunk01_first : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179Chunk01_second : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179Chunk01_third : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179Chunk01_fourth : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179Chunk01_fifth : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0179 : List (SampleRow 5) :=
  w150D5Samples0179Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179_first {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179_second {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179_third {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0179_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0180Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5982, 7002, 9024, 10320, 10872], 12⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307720⟩, ⟨21333368, 0⟩, ⟨5861104, 0⟩⟩⟩,
  ⟨⟨![7951, 9261, 11508, 14344, 14536], 16⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 1000026⟩, ⟨27777812, 0⟩, ⟨15541446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180Chunk01_first : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180Chunk01_second : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180Chunk01_third : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180Chunk01_fourth : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180Chunk01_fifth : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0180 : List (SampleRow 5) :=
  w150D5Samples0180Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180_first {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180_second {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180_third {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0180_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0181Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8520, 9880, 11272, 13424, 14504], 16⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨21333368, 0⟩, ⟨16641018, 0⟩⟩⟩,
  ⟨⟨![4080, 4880, 5424, 7136, 7280], 8⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 8230794⟩, ⟨27777812, 0⟩, ⟨26321360, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181Chunk01_first : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181Chunk01_second : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181Chunk01_third : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181Chunk01_fourth : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181Chunk01_fifth : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0181 : List (SampleRow 5) :=
  w150D5Samples0181Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181_first {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181_second {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181_third {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0181_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0182Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8172, 9764, 11508, 13700, 14456], 16⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨21333368, 0⟩, ⟨4974352, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182Chunk01_first : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182Chunk01_second : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182Chunk01_third : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182Chunk01_fourth : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182Chunk01_fifth : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0182 : List (SampleRow 5) :=
  w150D5Samples0182Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182_first {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182_second {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182_third {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0182_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0183Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6108, 7316, 8144, 10760, 10872], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨1307666, 0⟩, ⟨27777812, 0⟩, ⟨14654694, 0⟩⟩⟩,
  ⟨⟨![3549, 4059, 5196, 5706, 6690], 7⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨21333368, 0⟩, ⟨17527770, 0⟩⟩⟩,
  ⟨⟨![5070, 5682, 7004, 8512, 9732], 10⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 10538486⟩, ⟨27777812, 0⟩, ⟨27208112, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183Chunk01_first : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183Chunk01_second : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183Chunk01_third : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183Chunk01_fourth : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183Chunk01_fifth : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0183 : List (SampleRow 5) :=
  w150D5Samples0183Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183_first {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183_second {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183_third {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0183_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0184Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3954, 4566, 6084, 6696, 7500], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307720⟩, ⟨21333368, 0⟩, ⟨5861104, 0⟩⟩⟩,
  ⟨⟨![9215, 10317, 13838, 16796, 18234], 19⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 1000026⟩, ⟨27777812, 0⟩, ⟨15541446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184Chunk01_first : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184Chunk01_second : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184Chunk01_third : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184Chunk01_fourth : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184Chunk01_fifth : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0184 : List (SampleRow 5) :=
  w150D5Samples0184Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184_first {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184_second {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184_third {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0184_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0185Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2382, 3096, 3624, 4032, 4866], 5⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨10666702, 0⟩, ⟨9207258, 0⟩⟩⟩,
  ⟨⟨![3852, 4872, 5542, 6626, 7908], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 1000024⟩, ⟨17111146, 0⟩, ⟨18887600, 0⟩⟩⟩,
  ⟨⟨![5919, 6617, 7680, 9058, 10326], 11⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨21333368, 0⟩, ⟨16641018, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk01_first : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk01_second : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk01_third : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk01_fourth : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk01_fifth : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0185Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4732, 5336, 6108, 7714, 8510], 9⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 8230794⟩, ⟨27777812, 0⟩, ⟨26321360, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk02_first : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk02_second : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk02_third : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk02_fourth : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185Chunk02_fifth : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0185 : List (SampleRow 5) :=
  w150D5Samples0185Chunk01 ++ w150D5Samples0185Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185_first {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_first, w150D5Samples0185Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185_second {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_second, w150D5Samples0185Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185_third {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_third, w150D5Samples0185Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_fourth, w150D5Samples0185Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0185_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_fifth, w150D5Samples0185Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0186Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5106, 6212, 6894, 8068, 9720], 10⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨10666702, 0⟩, ⟨8320506, 0⟩⟩⟩,
  ⟨⟨![4988, 6204, 6784, 8194, 9830], 10⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨1307668, 0⟩, ⟨17111146, 0⟩, ⟨18000848, 0⟩⟩⟩,
  ⟨⟨![2806, 2814, 3388, 3934, 5058], 5⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨9538436, 0⟩, ⟨36, 0⟩, ⟨0, 6⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk01_first : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk01_second : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk01_third : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk01_fourth : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk01_fifth : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0186Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2798, 2806, 3388, 3942, 5066], 5⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨10846130, 0⟩, ⟨6444480, 0⟩, ⟨9680336, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk02_first : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk02_second : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk02_third : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk02_fourth : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186Chunk02_fifth : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0186 : List (SampleRow 5) :=
  w150D5Samples0186Chunk01 ++ w150D5Samples0186Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186_first {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_first, w150D5Samples0186Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186_second {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_second, w150D5Samples0186Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186_third {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_third, w150D5Samples0186Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_fourth, w150D5Samples0186Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0186_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_fifth, w150D5Samples0186Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0187Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4461, 4665, 6379, 7514, 9381], 9⟩, ⟨⟨10923050, 0⟩, ⟨0, 0⟩, ⟨0, 8230794⟩, ⟨27777812, 0⟩, ⟨27208112, 0⟩⟩⟩,
  ⟨⟨![2382, 2484, 3777, 4032, 5325], 5⟩, ⟨⟨14923050, 0⟩, ⟨0, 0⟩, ⟨0, 10384638⟩, ⟨27777812, 0⟩, ⟨40349992, 0⟩⟩⟩,
  ⟨⟨![5167, 5469, 7872, 9636, 11456], 11⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨1307666, 0⟩, ⟨27777812, 0⟩, ⟨15541446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk01_first : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk01_second : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk01_third : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk01_fourth : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk01_fifth : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0187Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2331, 2433, 3828, 4134, 5274], 5⟩, ⟨⟨10307666, 0⟩, ⟨0, 0⟩, ⟨0, 846178⟩, ⟨27777812, 0⟩, ⟨28683326, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk02_first : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk02_second : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk02_third : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk02_fourth : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187Chunk02_fifth : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0187 : List (SampleRow 5) :=
  w150D5Samples0187Chunk01 ++ w150D5Samples0187Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187_first {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_first, w150D5Samples0187Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187_second {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_second, w150D5Samples0187Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187_third {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_third, w150D5Samples0187Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_fourth, w150D5Samples0187Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0187_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_fifth, w150D5Samples0187Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0188Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6277, 7321, 8989, 10556, 13657], 13⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨1307668, 0⟩, ⟨17111146, 0⟩, ⟨18887600, 0⟩⟩⟩,
  ⟨⟨![2331, 2535, 3675, 4032, 5427], 5⟩, ⟨⟨10307666, 0⟩, ⟨0, 0⟩, ⟨0, 846176⟩, ⟨17111146, 0⟩, ⟨32029480, 0⟩⟩⟩,
  ⟨⟨![5573, 5801, 7527, 8866, 11833], 11⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨10846130, 0⟩, ⟨6444480, 0⟩, ⟨10567088, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188Chunk01_first : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188Chunk01_second : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188Chunk01_third : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188Chunk01_fourth : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188Chunk01_fifth : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0188 : List (SampleRow 5) :=
  w150D5Samples0188Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188_first {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188_second {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188_third {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0188_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0189Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2382, 2484, 3573, 4032, 5529], 5⟩, ⟨⟨5692282, 0⟩, ⟨0, 0⟩, ⟨8692286, 0⟩, ⟨6444480, 0⟩, ⟨23708968, 0⟩⟩⟩,
  ⟨⟨![4056, 4888, 5424, 6304, 8128], 8⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨3615360, 0⟩, ⟨17111146, 0⟩, ⟨18000848, 0⟩⟩⟩,
  ⟨⟨![3344, 3368, 4064, 4724, 6100], 6⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨13153822, 0⟩, ⟨6444480, 0⟩, ⟨9680336, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk01_first : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk01_second : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk01_third : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk01_fourth : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk01_fifth : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0189Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4261, 4575, 6108, 7388, 10068], 9⟩, ⟨⟨2307664, 0⟩, ⟨0, 0⟩, ⟨11461514, 0⟩, ⟨6444480, 0⟩, ⟨10567088, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk02_first : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk02_second : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk02_third : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk02_fourth : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189Chunk02_fifth : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0189 : List (SampleRow 5) :=
  w150D5Samples0189Chunk01 ++ w150D5Samples0189Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189_first {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_first, w150D5Samples0189Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189_second {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_second, w150D5Samples0189Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189_third {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_third, w150D5Samples0189Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_fourth, w150D5Samples0189Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0189_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_fifth, w150D5Samples0189Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0190Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5167, 5469, 7668, 8948, 12348], 11⟩, ⟨⟨2307664, 0⟩, ⟨0, 0⟩, ⟨5307670, 0⟩, ⟨6444480, 0⟩, ⟨23708968, 0⟩⟩⟩,
  ⟨⟨![3710, 3834, 5532, 6412, 9312], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨1769206, 0⟩, ⟨6444480, 0⟩, ⟨23708968, 0⟩⟩⟩,
  ⟨⟨![2293, 2319, 3406, 3956, 6026], 5⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨1769206, 0⟩, ⟨0, 1555520⟩, ⟨23708968, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190Chunk01_first : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190Chunk01_second : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190Chunk01_third : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190Chunk01_fourth : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190Chunk01_fifth : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0190 : List (SampleRow 5) :=
  w150D5Samples0190Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190_first {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190_second {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190_third {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0190_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0191Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7931, 9201, 11492, 14456, 14520], 16⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩,
  ⟨⟨![4068, 4876, 5424, 7208, 7224], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨3615364, 0⟩, ⟨11777812, 0⟩, ⟨14654694, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191Chunk01_first : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191Chunk01_second : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191Chunk01_third : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191Chunk01_fourth : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191Chunk01_fifth : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0191 : List (SampleRow 5) :=
  w150D5Samples0191Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191_first {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191_second {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191_third {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0191_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0192Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7666, 8406, 11660, 14496, 15372], 16⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩,
  ⟨⟨![3740, 3924, 5592, 7248, 8296], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192Chunk01_first : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192Chunk01_second : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192Chunk01_third : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192Chunk01_fourth : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192Chunk01_fifth : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0192 : List (SampleRow 5) :=
  w150D5Samples0192Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192_first {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192_second {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192_third {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0192_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0193Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5192, 5544, 7962, 10251, 10651], 11⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩,
  ⟨⟨![2323, 2409, 3466, 4646, 5156], 5⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩,
  ⟨⟨![6387, 7305, 10634, 11024, 11450], 13⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨48000026, 0⟩, ⟨0, 8⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193Chunk01_first : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193Chunk01_second : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193Chunk01_third : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193Chunk01_fourth : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193Chunk01_fifth : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0193 : List (SampleRow 5) :=
  w150D5Samples0193Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193_first {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193_second {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193_third {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0193_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0194Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6291, 7377, 9528, 9678, 10326], 12⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨48000026, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![6336, 7152, 10542, 11010, 11760], 13⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨32000026, 0⟩, ⟨0, 8⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194Chunk01_first : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194Chunk01_second : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194Chunk01_third : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194Chunk01_fourth : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194Chunk01_fifth : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0194 : List (SampleRow 5) :=
  w150D5Samples0194Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194_first {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194_second {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194_third {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0194_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0195Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4251, 4545, 7368, 8064, 8172], 9⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 2153876⟩, ⟨32000026, 0⟩, ⟨13141872, 0⟩⟩⟩,
  ⟨⟨![4074, 4878, 6300, 6324, 7224], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨32000026, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![3396, 3804, 5604, 5808, 6588], 7⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨32000026, 0⟩, ⟨0, 8⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk01_first : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk01_second : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk01_third : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk01_fourth : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk01_fifth : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0195Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4707, 5001, 8052, 8724, 9516], 10⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 2153876⟩, ⟨32000026, 0⟩, ⟨13141872, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk02_first : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk02_second : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk02_third : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk02_fourth : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195Chunk02_fifth : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0195 : List (SampleRow 5) :=
  w150D5Samples0195Chunk01 ++ w150D5Samples0195Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195_first {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_first, w150D5Samples0195Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195_second {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_second, w150D5Samples0195Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195_third {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_third, w150D5Samples0195Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_fourth, w150D5Samples0195Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0195_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_fifth, w150D5Samples0195Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0196Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2331, 2433, 4083, 4185, 4968], 5⟩, ⟨⟨7999974, 0⟩, ⟨0, 0⟩, ⟨0, 4307720⟩, ⟨32000026, 0⟩, ⟨26283752, 0⟩⟩⟩,
  ⟨⟨![2331, 2433, 3981, 4083, 5172], 5⟩, ⟨⟨12615358, 0⟩, ⟨0, 0⟩, ⟨307664, 0⟩, ⟨32000026, 0⟩, ⟨26283752, 0⟩⟩⟩,
  ⟨⟨![4239, 4509, 7344, 8136, 8172], 9⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨153822, 0⟩, ⟨16000026, 0⟩, ⟨13141872, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk01_first : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk01_second : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk01_third : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk01_fourth : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk01_fifth : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0196Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3732, 3900, 6456, 7248, 7464], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨153822, 0⟩, ⟨16000026, 0⟩, ⟨13141872, 0⟩⟩⟩,
  ⟨⟨![2319, 2397, 4008, 4599, 4677], 5⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨153822, 0⟩, ⟨16000026, 0⟩, ⟨13141872, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk02_first : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk02_second : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk02_third : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk02_fourth : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196Chunk02_fifth : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0196 : List (SampleRow 5) :=
  w150D5Samples0196Chunk01 ++ w150D5Samples0196Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196_first {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_first, w150D5Samples0196Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196_second {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_second, w150D5Samples0196Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196_third {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_third, w150D5Samples0196Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_fourth, w150D5Samples0196Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0196_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_fifth, w150D5Samples0196Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0197Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4992, 5304, 5328, 5352, 7824], 8⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615354, 0⟩, ⟨0, 136000022⟩, ⟨7626928, 0⟩⟩⟩,
  ⟨⟨![4296, 5304, 5328, 5352, 8520], 8⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615354, 0⟩, ⟨0, 136000022⟩, ⟨7626928, 0⟩⟩⟩,
  ⟨⟨![3840, 5304, 5328, 5352, 8976], 8⟩, ⟨⟨0, 1576946⟩, ⟨0, 0⟩, ⟨133653812, 0⟩, ⟨0, 136000022⟩, ⟨7626928, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk01_first : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk01_second : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk01_third : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk01_fourth : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk01_fifth : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0197Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2376, 3312, 3324, 3336, 5652], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨137999970, 0⟩, ⟨0, 136000022⟩, ⟨7626928, 0⟩⟩⟩,
  ⟨⟨![2352, 3312, 3324, 3348, 5664], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨131538430, 0⟩, ⟨0, 136000022⟩, ⟨18968808, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk02_first : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk02_second : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk02_third : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk02_fourth : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197Chunk02_fifth : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0197 : List (SampleRow 5) :=
  w150D5Samples0197Chunk01 ++ w150D5Samples0197Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197_first {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_first, w150D5Samples0197Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197_second {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_second, w150D5Samples0197Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197_third {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_third, w150D5Samples0197Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_fourth, w150D5Samples0197Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0197_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_fifth, w150D5Samples0197Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0198Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2328, 3312, 3336, 3348, 5676], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨125076890, 0⟩, ⟨0, 136000022⟩, ⟨30310688, 0⟩⟩⟩,
  ⟨⟨![2772, 3972, 3984, 4008, 6864], 6⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨118615350, 0⟩, ⟨0, 136000022⟩, ⟨41652568, 0⟩⟩⟩,
  ⟨⟨![7440, 7968, 8016, 8088, 11688], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615354, 0⟩, ⟨0, 136000008⟩, ⟨5661526, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198Chunk01_first : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198Chunk01_second : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198Chunk01_third : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198Chunk01_fourth : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198Chunk01_fifth : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0198 : List (SampleRow 5) :=
  w150D5Samples0198Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198_first {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198_second {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198_third {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0198_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0199Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6348, 7968, 8016, 8088, 12780], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615354, 0⟩, ⟨0, 136000008⟩, ⟨5661526, 0⟩⟩⟩,
  ⟨⟨![5676, 7968, 8016, 8088, 13452], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨135230736, 0⟩, ⟨0, 136000008⟩, ⟨5661528, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199Chunk01_first : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199Chunk01_second : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199Chunk01_third : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199Chunk01_fourth : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199Chunk01_fifth : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0199 : List (SampleRow 5) :=
  w150D5Samples0199Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199_first {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199_second {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199_third {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0199_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0200Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4660, 6642, 6682, 6748, 11268], 10⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨128769198, 0⟩, ⟨0, 136000008⟩, ⟨17003406, 0⟩⟩⟩,
  ⟨⟨![4644, 6638, 6666, 6744, 11308], 10⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨131538430, 0⟩, ⟨0, 136000008⟩, ⟨17003406, 0⟩⟩⟩,
  ⟨⟨![4600, 6628, 6688, 6744, 11340], 10⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨125076890, 0⟩, ⟨0, 8⟩, ⟨183174560, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200Chunk01_first : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200Chunk01_second : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200Chunk01_third : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200Chunk01_fourth : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200Chunk01_fifth : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0200 : List (SampleRow 5) :=
  w150D5Samples0200Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200_first {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200_second {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200_third {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0200_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0201Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3668, 5300, 5320, 5392, 9120], 8⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨118615350, 0⟩, ⟨135999992, 0⟩, ⟨349345714, 0⟩⟩⟩,
  ⟨⟨![5706, 5976, 6012, 6840, 7866], 9⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076956⟩, ⟨31999998, 0⟩, ⟨35769232, 0⟩⟩⟩,
  ⟨⟨![4968, 5304, 5328, 5976, 7224], 8⟩, ⟨⟨9230744, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨7999998, 0⟩, ⟨43143592, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk01_first : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk01_second : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk01_third : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk01_fourth : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk01_fifth : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0201Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4944, 5304, 5352, 5952, 7248], 8⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨5333332, 0⟩, ⟨28919874, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk02_first : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk02_second : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk02_third : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk02_fourth : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201Chunk02_fifth : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0201 : List (SampleRow 5) :=
  w150D5Samples0201Chunk01 ++ w150D5Samples0201Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201_first {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_first, w150D5Samples0201Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201_second {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_second, w150D5Samples0201Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201_third {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_third, w150D5Samples0201Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_fourth, w150D5Samples0201Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0201_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_fifth, w150D5Samples0201Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0202Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4920, 5328, 5352, 5928, 7272], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666666, 0⟩, ⟨14696156, 0⟩⟩⟩,
  ⟨⟨![6768, 7968, 8016, 8892, 11556], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666666, 0⟩, ⟨14696156, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202Chunk01_first : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202Chunk01_second : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202Chunk01_third : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202Chunk01_fourth : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202Chunk01_fifth : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0202 : List (SampleRow 5) :=
  w150D5Samples0202Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202_first {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202_second {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202_third {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0202_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0203Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7368, 7968, 8016, 8232, 11616], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538436, 0⟩, ⟨0, 0⟩, ⟨5661540, 0⟩⟩⟩,
  ⟨⟨![4482, 5976, 6012, 6534, 9396], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666666, 0⟩, ⟨14696156, 0⟩⟩⟩,
  ⟨⟨![4632, 6624, 6672, 7422, 10650], 10⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461564⟩, ⟨2666666, 0⟩, ⟨26038036, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203Chunk01_first : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203Chunk01_second : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203Chunk01_third : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203Chunk01_fourth : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203Chunk01_fifth : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0203 : List (SampleRow 5) :=
  w150D5Samples0203Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203_first {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203_second {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203_third {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0203_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0204Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7188, 9288, 9348, 9600, 14976], 14⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538436, 0⟩, ⟨0, 0⟩, ⟨5661540, 0⟩⟩⟩,
  ⟨⟨![3264, 4632, 4668, 4860, 7776], 7⟩, ⟨⟨0, 615408⟩, ⟨0, 0⟩, ⟨7076898, 0⟩, ⟨0, 0⟩, ⟨17003420, 0⟩⟩⟩,
  ⟨⟨![4236, 5976, 6012, 6108, 10068], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨14153818, 0⟩, ⟨0, 0⟩, ⟨5661540, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204Chunk01_first : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204Chunk01_second : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204Chunk01_third : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204Chunk01_fourth : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204Chunk01_fifth : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0204 : List (SampleRow 5) :=
  w150D5Samples0204Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204_first {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204_second {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204_third {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0204_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0205Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6484, 9282, 9346, 9568, 15720], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨7692280, 0⟩, ⟨0, 0⟩, ⟨17003420, 0⟩⟩⟩,
  ⟨⟨![4140, 5966, 5994, 6120, 10180], 9⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨10461512, 0⟩, ⟨0, 0⟩, ⟨17003420, 0⟩⟩⟩,
  ⟨⟨![3664, 5296, 5344, 5424, 9072], 8⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨0, 134769258⟩, ⟨138666666, 0⟩, ⟨182136112, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205Chunk01_first : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205Chunk01_second : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205Chunk01_third : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205Chunk01_fourth : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205Chunk01_fifth : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0205 : List (SampleRow 5) :=
  w150D5Samples0205Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205_first {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205_second {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205_third {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0205_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0206Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2288, 3308, 3316, 3388, 5700], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨0, 280000028⟩, ⟨277333332, 0⟩, ⟨347268804, 0⟩⟩⟩,
  ⟨⟨![7110, 7968, 8016, 9828, 10278], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076962⟩, ⟨47999988, 0⟩, ⟨28307692, 0⟩⟩⟩,
  ⟨⟨![4212, 5304, 5328, 6732, 7224], 8⟩, ⟨⟨9230744, 0⟩, ⟨0, 0⟩, ⟨0, 19076956⟩, ⟨23999988, 0⟩, ⟨35682052, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk01_first : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk01_second : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk01_third : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk01_fourth : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk01_fifth : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0206Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2352, 3312, 3324, 4488, 4524], 5⟩, ⟨⟨13230744, 0⟩, ⟨0, 0⟩, ⟨0, 21538494⟩, ⟨23999988, 0⟩, ⟨47023932, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk02_first : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk02_second : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk02_third : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk02_fourth : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206Chunk02_fifth : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0206 : List (SampleRow 5) :=
  w150D5Samples0206Chunk01 ++ w150D5Samples0206Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206_first {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_first, w150D5Samples0206Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206_second {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_second, w150D5Samples0206Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206_third {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_third, w150D5Samples0206Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_fourth, w150D5Samples0206Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0206_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_fifth, w150D5Samples0206Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0207Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4176, 5304, 5352, 6720, 7248], 8⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨15999988, 0⟩, ⟨22944230, 0⟩⟩⟩,
  ⟨⟨![2796, 3972, 4008, 5376, 5448], 6⟩, ⟨⟨8615360, 0⟩, ⟨0, 0⟩, ⟨0, 12000032⟩, ⟨15999988, 0⟩, ⟨34286110, 0⟩⟩⟩,
  ⟨⟨![4140, 5328, 5352, 6708, 7272], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨7999988, 0⟩, ⟨10206408, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk01_first : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk01_second : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk01_third : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk01_fourth : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk01_fifth : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0207Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3240, 4650, 4674, 6264, 6372], 7⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461570⟩, ⟨7999988, 0⟩, ⟨21548288, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk02_first : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk02_second : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk02_third : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk02_fourth : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207Chunk02_fifth : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0207 : List (SampleRow 5) :=
  w150D5Samples0207Chunk01 ++ w150D5Samples0207Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207_first {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_first, w150D5Samples0207Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207_second {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_second, w150D5Samples0207Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207_third {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_third, w150D5Samples0207Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_fourth, w150D5Samples0207Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0207_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_fifth, w150D5Samples0207Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite
